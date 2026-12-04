/-!
# Epochs inside the real `pop`: safe, yet one stalled reader leaks everything

`Epoch.lean` modelled epoch reclamation abstractly, so it never showed the
scheme was *safe*: its leak result compared an unproved scheme. This file puts
Turon's epochs into the same Treiber `pop` as `Reclaim.lean`, with a real
dereference that can fail.

A thread's `pop` loops forever:

1. `start`: pin: set active and copy the global epoch;
2. `load`: read `top = c` (if empty, skip to `unpin`);
3. `readNext t`: dereference `t` (a use-after-free if `t` is freed);
4. `cas t`: `CAS(top, t, t.next)`. On success, retire `t` at the *global*
   epoch; on failure, reload while still pinned;
5. `unpin`: clear active;
6. `collect`: if every active thread is in the current epoch, advance it and
   free garbage from two epochs ago;
7. back to `start`.

## Results

* `ep_safe`: no use-after-free, for every number of threads, every stack size
  and every schedule.
* `ep_stall_leak`: thread 0 pins, loads `top = node 0` and stalls just before
  dereferencing it. Thread 1 then pops all `N` remaining nodes, really
  succeeding each time (`pops 1 = N`), and every retired node stays unfreed.
* `ep_stall_then_resume_safe`: if thread 0 later resumes and dereferences
  node 0, that is safe. That is exactly *why* nothing could be freed: the
  scheme cannot tell which nodes the stalled thread might still touch, so it
  keeps them all.

Everything assumes sequentially consistent memory. Crossbeam uses SeqCst
fences to get this ordering on real hardware.
-/

namespace RustSafety.EpochPop

inductive PC where
  | start
  | load
  | readNext (t : Nat)
  | cas (t : Nat)
  | unpin
  | collect
  deriving DecidableEq, Repr

/-- The `pc`s at which a thread is inside its pinned region. -/
def pinned : PC → Bool
  | .load       => true
  | .readNext _ => true
  | .cas _      => true
  | _           => false

structure State (n : Nat) where
  epoch   : Nat
  active  : Fin n → Bool
  localE  : Fin n → Nat
  /-- Index of the top node; empty when `c ≥ M`. -/
  c       : Nat
  /-- Retired, not yet freed nodes: `(node, epoch it was retired in)`. -/
  garbage : List (Nat × Nat)
  freed   : Nat → Bool
  pc      : Fin n → PC
  pops    : Fin n → Nat
  uaf     : Bool

def upd {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

@[simp] theorem upd_same {α n} (f : Fin n → α) (i : Fin n) (a : α) : upd f i a i = a := by
  simp [upd]

theorem upd_other {α n} (f : Fin n → α) {i j : Fin n} (a : α) (h : j ≠ i) :
    upd f i a j = f j := by
  simp [upd, h]

def step {n : Nat} (M : Nat) (s : State n) (i : Fin n) : State n :=
  match s.pc i with
  | .start =>
    { s with active := upd s.active i true, localE := upd s.localE i s.epoch,
             pc := upd s.pc i .load }
  | .load =>
    if s.c < M then { s with pc := upd s.pc i (.readNext s.c) }
    else { s with pc := upd s.pc i .unpin }
  | .readNext t =>
    if s.freed t then { s with uaf := true, pc := upd s.pc i .unpin }
    else { s with pc := upd s.pc i (.cas t) }
  | .cas t =>
    if s.c = t then
      { s with c := t + 1, garbage := (t, s.epoch) :: s.garbage,
               pops := upd s.pops i (s.pops i + 1), pc := upd s.pc i .unpin }
    else { s with pc := upd s.pc i .load }
  | .unpin =>
    { s with active := upd s.active i false, pc := upd s.pc i .collect }
  | .collect =>
    if ∀ j, s.active j = true → s.localE j = s.epoch then
      -- advance to `epoch + 1` and free what was retired two epochs before it
      { s with epoch := s.epoch + 1,
               freed := fun x => s.freed x ||
                 decide (x ∈ (s.garbage.filter (fun g => decide (g.2 < s.epoch))).map Prod.fst),
               garbage := s.garbage.filter (fun g => decide (s.epoch ≤ g.2)),
               pc := upd s.pc i .start }
    else { s with pc := upd s.pc i .start }

def run {n : Nat} (M : Nat) (s : State n) : List (Fin n) → State n
  | []      => s
  | i :: is => run M (step M s i) is

theorem run_append {n} (M : Nat) (s : State n) (l₁ l₂ : List (Fin n)) :
    run M s (l₁ ++ l₂) = run M (run M s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

def init (n : Nat) : State n where
  epoch   := 0
  active  := fun _ => false
  localE  := fun _ => 0
  c       := 0
  garbage := []
  freed   := fun _ => false
  pc      := fun _ => .start
  pops    := fun _ => 0
  uaf     := false

/-! ## Safety -/

structure Inv {n : Nat} (s : State n) : Prop where
  /-- A pinned thread's local epoch is the global epoch or one behind it. -/
  ep : ∀ j, s.active j = true → s.localE j ≤ s.epoch ∧ s.epoch ≤ s.localE j + 1
  /-- A thread inside its pinned region is active. -/
  pn : ∀ j, pinned (s.pc j) = true → s.active j = true
  fr : ∀ x, s.freed x = true → x < s.c
  gb : ∀ g ∈ s.garbage, g.1 < s.c
  /-- A node about to be dereferenced is not freed, and is either still in the
  stack or was retired no earlier than the reader's epoch. -/
  rd : ∀ j t, s.pc j = .readNext t →
    s.freed t = false ∧ (s.c ≤ t ∨ ∀ e, (t, e) ∈ s.garbage → s.localE j ≤ e)
  ok : s.uaf = false

theorem inv_pc {n} {s : State n} (hI : Inv s) (i : Fin n) (p : PC)
    (hpn : pinned p = true → s.active i = true)
    (hrd : ∀ t, p = .readNext t →
      s.freed t = false ∧ (s.c ≤ t ∨ ∀ e, (t, e) ∈ s.garbage → s.localE i ≤ e)) :
    Inv { s with pc := upd s.pc i p } := by
  refine ⟨hI.ep, ?_, hI.fr, hI.gb, ?_, hI.ok⟩
  · intro j hj
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; simp only [upd_same] at hj; exact hpn hj
    · rw [upd_other _ _ hji] at hj; exact hI.pn j hj
  · intro j t hj
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; simp only [upd_same] at hj; exact hrd t hj
    · rw [upd_other _ _ hji] at hj; exact hI.rd j t hj

theorem init_inv (n : Nat) : Inv (init n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [init, pinned]

theorem step_inv {n} {M : Nat} {s : State n} (hI : Inv s) (i : Fin n) :
    Inv (step M s i) := by
  rcases hpc : s.pc i with _ | _ | t | t | _ | _
  · -- start: pin
    simp only [step, hpc]
    refine ⟨?_, ?_, hI.fr, hI.gb, ?_, hI.ok⟩
    · intro j hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp
      · rw [upd_other _ _ hji] at hj ⊢; exact hI.ep j hj
    · intro j hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp
      · rw [upd_other _ _ hji] at hj; rw [upd_other _ _ hji]; exact hI.pn j hj
    · intro j t hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · rw [upd_other _ _ hji] at hj; rw [upd_other _ _ hji]; exact hI.rd j t hj
  · -- load
    have ha : s.active i = true := hI.pn i (by simp [hpc, pinned])
    simp only [step, hpc]
    split
    · apply inv_pc hI
      · intro _; exact ha
      · intro t h; cases h
        refine ⟨?_, Or.inl (Nat.le_refl _)⟩
        cases hf : s.freed s.c
        · rfl
        · exact absurd (hI.fr _ hf) (Nat.lt_irrefl _)
    · apply inv_pc hI
      · intro h; simp [pinned] at h
      · intro t h; cases h
  · -- readNext
    have ha : s.active i = true := hI.pn i (by simp [hpc, pinned])
    have hf := (hI.rd i t hpc).1
    simp only [step, hpc, hf]
    apply inv_pc hI
    · intro _; exact ha
    · intro t' h; cases h
  · -- cas
    have ha : s.active i = true := hI.pn i (by simp [hpc, pinned])
    simp only [step, hpc]
    split
    · rename_i hc
      subst hc
      refine ⟨hI.ep, ?_, ?_, ?_, ?_, hI.ok⟩
      · intro j hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp [pinned] at hj
        · rw [upd_other _ _ hji] at hj; exact hI.pn j hj
      · intro x hx; dsimp only at hx ⊢; have := hI.fr x hx; omega
      · intro g hg
        dsimp only at hg ⊢
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · simp
        · have := hI.gb g hg; omega
      · intro j t' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [upd_other _ _ hji] at hj
          have hj' := hI.rd j t' hj
          have haj : s.active j = true := hI.pn j (by simp [hj, pinned])
          refine ⟨hj'.1, ?_⟩
          by_cases ht : t' = s.c
          · -- the reader holds exactly the node just retired, at the current epoch
            subst ht
            refine Or.inr ?_
            intro e he
            simp only [List.mem_cons, Prod.mk.injEq] at he
            rcases he with ⟨-, rfl⟩ | he
            · exact (hI.ep j haj).1
            · have := hI.gb _ he; simp at this
          · rcases hj'.2 with h | h
            · exact Or.inl (by omega)
            · refine Or.inr ?_
              intro e he
              simp only [List.mem_cons, Prod.mk.injEq] at he
              rcases he with ⟨h', -⟩ | he
              · exact absurd h' ht
              · exact h e he
    · apply inv_pc hI
      · intro _; exact ha
      · intro t' h; cases h
  · -- unpin
    simp only [step, hpc]
    refine ⟨?_, ?_, hI.fr, hI.gb, ?_, hI.ok⟩
    · intro j hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · rw [upd_other _ _ hji] at hj; exact hI.ep j hj
    · intro j hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp [pinned] at hj
      · rw [upd_other _ _ hji] at hj; rw [upd_other _ _ hji]; exact hI.pn j hj
    · intro j t hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · rw [upd_other _ _ hji] at hj; exact hI.rd j t hj
  · -- collect
    simp only [step, hpc]
    split
    · rename_i hadv
      refine ⟨?_, ?_, ?_, ?_, ?_, hI.ok⟩
      · intro j hj
        dsimp only at hj ⊢
        have := hadv j hj; omega
      · intro j hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp [pinned] at hj
        · rw [upd_other _ _ hji] at hj; exact hI.pn j hj
      · intro x hx
        dsimp only at hx ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_map, List.mem_filter] at hx
        rcases hx with hx | ⟨g, ⟨hg, -⟩, rfl⟩
        · exact hI.fr x hx
        · exact hI.gb g hg
      · intro g hg
        dsimp only at hg ⊢
        simp only [List.mem_filter] at hg
        exact hI.gb g hg.1
      · intro j t hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [upd_other _ _ hji] at hj
          have hj' := hI.rd j t hj
          have haj : s.active j = true := hI.pn j (by simp [hj, pinned])
          have hl := hadv j haj
          refine ⟨?_, ?_⟩
          · simp only [hj'.1, Bool.false_or, decide_eq_false_iff_not, List.mem_map,
              List.mem_filter, decide_eq_true_eq, not_exists, not_and]
            intro g hg hlt
            rcases hj'.2 with h | h
            · have := hI.gb g hg.1; omega
            · have := h g.2 (by simpa [← hlt] using hg.1); omega
          · rcases hj'.2 with h | h
            · exact Or.inl h
            · refine Or.inr ?_
              intro e he
              simp only [List.mem_filter] at he
              exact h e he.1
    · apply inv_pc hI
      · intro h; simp [pinned] at h
      · intro t h; cases h

theorem run_inv {n} {M : Nat} {s : State n} (hI : Inv s) (sched : List (Fin n)) :
    Inv (run M s sched) := by
  induction sched generalizing s with
  | nil => exact hI
  | cons i is ih => exact ih (step_inv hI i)

/-- **Safety.** No use-after-free, for every number of threads, every stack
size and every schedule. -/
theorem ep_safe {n} (M : Nat) (sched : List (Fin n)) : (run M (init n) sched).uaf = false :=
  (run_inv (init_inv n) sched).ok

/-! ## One stalled reader blocks all reclamation -/

/-- Thread 0 pins, loads `top = node 0`, and stalls just before dereferencing
it. -/
def stalled (M : Nat) : State 2 := run M (init 2) [0, 0]

theorem stalled_facts (M : Nat) (hM : 0 < M) :
    (stalled M).pc 1 = .start ∧ (stalled M).c = 0 ∧ (stalled M).pops 1 = 0 ∧
      (stalled M).garbage = [] ∧ (stalled M).active 0 = true ∧ (stalled M).localE 0 = 0 ∧
      (stalled M).pc 0 = .readNext 0 := by
  simp [stalled, run, step, init, hM, upd]

/-- Five steps of a thread at `start` on a non-empty stack, with no
interference: pin, load, dereference, a successful CAS that retires the top,
unpin. -/
theorem five_steps {n} (M : Nat) (s : State n) (i : Fin n) (hp : s.pc i = .start)
    (hc : s.c < M) (hf : s.freed s.c = false) :
    (run M s (List.replicate 5 i)).pc i = .collect ∧
      (run M s (List.replicate 5 i)).c = s.c + 1 ∧
      (run M s (List.replicate 5 i)).pops i = s.pops i + 1 ∧
      (run M s (List.replicate 5 i)).garbage = (s.c, s.epoch) :: s.garbage ∧
      (run M s (List.replicate 5 i)).freed = s.freed ∧
      (∀ j, j ≠ i → (run M s (List.replicate 5 i)).active j = s.active j ∧
        (run M s (List.replicate 5 i)).localE j = s.localE j) := by
  simp [run, List.replicate, step, hp, hc, hf]
  intro j hj
  simp [upd, hj]

/-- A `collect` keeps all garbage when a pinned thread's local epoch is no
later than every retirement epoch. -/
theorem collect_keeps {n} (M : Nat) (s : State n) (i k : Fin n) (hp : s.pc i = .collect)
    (ha : s.active k = true) (hall : ∀ g ∈ s.garbage, s.localE k ≤ g.2) :
    (step M s i).garbage = s.garbage ∧ (step M s i).freed = s.freed ∧
      (step M s i).pc i = .start ∧
      (step M s i).c = s.c ∧ (step M s i).pops = s.pops ∧
      (step M s i).active = s.active ∧ (step M s i).localE = s.localE := by
  simp only [step, hp]
  split
  · rename_i hadv
    have hl := hadv k ha
    have hnil : s.garbage.filter (fun g => decide (g.2 < s.epoch)) = [] := by
      apply List.filter_eq_nil_iff.2
      intro g hg
      have := hall g hg
      simp only [decide_eq_true_eq]; omega
    refine ⟨?_, ?_, by simp, rfl, rfl, rfl, rfl⟩
    · dsimp only
      apply List.filter_eq_self.2
      intro g hg
      have := hall g hg
      simp only [decide_eq_true_eq]; omega
    · funext x; dsimp only; rw [hnil]; simp
  · exact ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩

/-- `m` complete operations by thread 1. -/
def ops : Nat → List (Fin 2)
  | 0     => []
  | m + 1 => ops m ++ List.replicate 6 1

theorem ops_not (m : Nat) : ∀ x ∈ ops m, x ≠ 0 := by
  induction m with
  | zero => simp [ops]
  | succ m ih =>
    intro x hx
    simp only [ops, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨-, rfl⟩
    · exact ih x hx
    · decide

/-- **Theorem 3 in the real `pop`.** Thread 0 stalls holding `node 0`. On a
stack of `N + 1` nodes, thread 1 then really pops `N` nodes, and all `N`
retired nodes stay unfreed. -/
theorem ep_stall_leak (N : Nat) :
    (run (N + 1) (stalled (N + 1)) (ops N)).pops 1 = N ∧
      N ≤ (run (N + 1) (stalled (N + 1)) (ops N)).garbage.length ∧
      (run (N + 1) (stalled (N + 1)) (ops N)).freed = (stalled (N + 1)).freed := by
  have hS := stalled_facts (N + 1) (by omega)
  -- the state after `m` operations by thread 1
  suffices h : ∀ m, m ≤ N →
      Inv (run (N + 1) (stalled (N + 1)) (ops m)) ∧
      (run (N + 1) (stalled (N + 1)) (ops m)).pc 1 = .start ∧
      (run (N + 1) (stalled (N + 1)) (ops m)).c = m ∧
      (run (N + 1) (stalled (N + 1)) (ops m)).pops 1 = m ∧
      m ≤ (run (N + 1) (stalled (N + 1)) (ops m)).garbage.length ∧
      (run (N + 1) (stalled (N + 1)) (ops m)).active 0 = true ∧
      (run (N + 1) (stalled (N + 1)) (ops m)).localE 0 = 0 ∧
      (run (N + 1) (stalled (N + 1)) (ops m)).freed = (stalled (N + 1)).freed by
    obtain ⟨-, -, -, h4, h5, -, -, h8⟩ := h N (Nat.le_refl _)
    exact ⟨h4, h5, h8⟩
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hS
    exact ⟨run_inv (init_inv 2) _, h1, h2, h3, Nat.zero_le _, h5, h6, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨I, p1, hc, hpops, hg, ha, hl, hfr⟩ := ih (by omega)
    simp only [ops, run_append]
    generalize run (N + 1) (stalled (N + 1)) (ops m) = s at I p1 hc hpops hg ha hl hfr ⊢
    have hf : s.freed s.c = false := by
      cases h : s.freed s.c
      · rfl
      · exact absurd (I.fr _ h) (Nat.lt_irrefl _)
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := five_steps (N + 1) s 1 p1 (by omega) hf
    obtain ⟨a0, l0⟩ := q6 0 (by decide)
    have e : List.replicate 6 (1 : Fin 2) = List.replicate 5 1 ++ [1] := rfl
    rw [e, run_append]
    have I5 : Inv (run (N + 1) s (List.replicate 5 1)) := run_inv I _
    generalize run (N + 1) s (List.replicate 5 1) = s5 at q1 q2 q3 q4 q5 a0 l0 I5 ⊢
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ :=
      collect_keeps (N + 1) s5 1 0 q1 (by rw [a0]; exact ha) (by intro g _; rw [l0, hl]; omega)
    refine ⟨run_inv I5 [1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact k3
    · simp only [run]; rw [k4, q2, hc]
    · simp only [run]; rw [k5, q3, hpops]
    · simp only [run]; rw [k1, q4]; simp; omega
    · simp only [run]; rw [k6, a0, ha]
    · simp only [run]; rw [k7, l0, hl]
    · simp only [run]; rw [k2, q5, hfr]

/-- And the stalled thread may safely resume: the dereference it was about to
make is not a use-after-free. That is why nothing could be freed. -/
theorem ep_stall_then_resume_safe (N : Nat) :
    (step (N + 1) (run (N + 1) (stalled (N + 1)) (ops N)) 0).uaf = false := by
  have h := ep_safe (N + 1) ([0, 0] ++ ops N ++ [0])
  simpa [run_append, stalled, run] using h

end RustSafety.EpochPop
