/-!
# Hazard pointers inside the real `pop`: safety, bound, and why validation matters

`Hazard.lean` modelled hazard pointers abstractly: no thread ever dereferenced
a node, and "protect" was a single atomic step. A referee pointed out that a
bound proved there would also hold for a broken scheme. This file puts hazard
pointers into the same Treiber `pop` as `Reclaim.lean`, with a real
dereference that can fail.

A thread's `pop` loops forever:

1. `start`: read `top = c`;
2. `protect t`: publish `t` in this thread's hazard slot;
3. `validate t`: re-read `top`; if it is no longer `t`, retry from `start`;
4. `readNext t`: dereference `t` (a use-after-free if `t` is freed);
5. `cas t`: `CAS(top, t, t.next)`. On success, clear the slot and retire `t`;
6. `collect`: free every retired node that no hazard slot names;
7. back to `start`.

The parameter `V` switches step 3 on (`true`) or off (`false`).

## Results

* `hp_safe` (with validation): no use-after-free, for every number of threads,
  every stack size and every schedule.
* `hp_bound`: right after any `collect`, at most `n` retired nodes remain
  unfreed. This holds in every reachable state, so a stalled thread can pin at
  most the node in its own slot.
* `hp_reclaims`: running alone, a thread does free what it pops.
* `no_validation_uaf`: without step 3, a concrete schedule causes a
  use-after-free. The reader published its hazard *after* the remover had
  already scanned. So the published hazard alone isn't enough: correctness
  rests on the reader re-checking shared state after publishing, which is a
  runtime handshake with every collector.

Everything assumes sequentially consistent memory. On real hardware, steps 2
and 3 need a store-load fence (SeqCst) between them.
-/

namespace RustSafety.HazardPop

inductive PC where
  | start
  | protect (t : Nat)
  | validate (t : Nat)
  | readNext (t : Nat)
  | cas (t : Nat)
  | collect
  deriving DecidableEq, Repr

structure State (n : Nat) where
  /-- Index of the top node; empty when `c ≥ M`. -/
  c       : Nat
  /-- Each thread's hazard slot. -/
  hp      : Fin n → Option Nat
  /-- Retired, not yet freed nodes. -/
  garbage : List Nat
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

/-- The nodes currently named by some hazard slot. -/
def hazards {n : Nat} (s : State n) : List Nat := (List.finRange n).filterMap s.hp

theorem mem_hazards {n} {s : State n} {j : Fin n} {t : Nat} (h : s.hp j = some t) :
    t ∈ hazards s :=
  List.mem_filterMap.2 ⟨j, List.mem_finRange j, h⟩

theorem hazards_length {n} (s : State n) : (hazards s).length ≤ n := by
  unfold hazards
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

def step {n : Nat} (V : Bool) (M : Nat) (s : State n) (i : Fin n) : State n :=
  match s.pc i with
  | .start =>
    if s.c < M then { s with pc := upd s.pc i (.protect s.c) }
    else { s with pc := upd s.pc i .collect }
  | .protect t =>
    { s with hp := upd s.hp i (some t),
             pc := upd s.pc i (if V then .validate t else .readNext t) }
  | .validate t =>
    if s.c = t then { s with pc := upd s.pc i (.readNext t) }
    else { s with pc := upd s.pc i .start }
  | .readNext t =>
    if s.freed t then { s with uaf := true, pc := upd s.pc i .start }
    else { s with pc := upd s.pc i (.cas t) }
  | .cas t =>
    if s.c = t then
      { s with c := t + 1, garbage := t :: s.garbage, hp := upd s.hp i none,
               pops := upd s.pops i (s.pops i + 1), pc := upd s.pc i .collect }
    else { s with pc := upd s.pc i .start }
  | .collect =>
    { s with freed := fun x => s.freed x || decide (x ∈ s.garbage ∧ x ∉ hazards s),
             garbage := s.garbage.filter (fun x => decide (x ∈ hazards s)),
             pc := upd s.pc i .start }

def run {n : Nat} (V : Bool) (M : Nat) (s : State n) : List (Fin n) → State n
  | []      => s
  | i :: is => run V M (step V M s i) is

def init (n : Nat) : State n where
  c       := 0
  hp      := fun _ => none
  garbage := []
  freed   := fun _ => false
  pc      := fun _ => .start
  pops    := fun _ => 0
  uaf     := false

/-! ## Safety with validation -/

structure Inv {n : Nat} (s : State n) : Prop where
  fr : ∀ x, s.freed x = true → x < s.c
  gb : ∀ x ∈ s.garbage, x < s.c ∧ s.freed x = false
  nd : s.garbage.Nodup
  va : ∀ j t, s.pc j = .validate t → s.hp j = some t
  rd : ∀ j t, s.pc j = .readNext t → s.hp j = some t ∧ s.freed t = false
  ok : s.uaf = false

/-- Changing only thread `i`'s `pc` preserves the invariant, given the
obligations of the new `pc`. -/
theorem inv_pc {n} {s : State n} (hI : Inv s) (i : Fin n) (p : PC)
    (hva : ∀ t, p = .validate t → s.hp i = some t)
    (hrd : ∀ t, p = .readNext t → s.hp i = some t ∧ s.freed t = false) :
    Inv { s with pc := upd s.pc i p } := by
  refine ⟨hI.fr, hI.gb, hI.nd, ?_, ?_, hI.ok⟩
  · intro j t hj
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; simp only [upd_same] at hj; exact hva t hj
    · rw [upd_other _ _ hji] at hj; exact hI.va j t hj
  · intro j t hj
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; simp only [upd_same] at hj; exact hrd t hj
    · rw [upd_other _ _ hji] at hj; exact hI.rd j t hj

theorem init_inv (n : Nat) : Inv (init n) := by
  refine ⟨?_, ?_, List.nodup_nil, ?_, ?_, rfl⟩ <;> simp [init]

theorem step_inv {n} {M : Nat} {s : State n} (hI : Inv s) (i : Fin n) :
    Inv (step true M s i) := by
  rcases hpc : s.pc i with _ | t | t | t | t | _
  · -- start
    simp only [step, hpc]
    split
    · apply inv_pc hI <;> intro t h <;> cases h
    · apply inv_pc hI <;> intro t h <;> cases h
  · -- protect: publish the hazard, then validate
    simp only [step, hpc, ite_true]
    refine ⟨hI.fr, hI.gb, hI.nd, ?_, ?_, hI.ok⟩
    · intro j t' hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp only [upd_same, PC.validate.injEq] at hj; subst hj; simp
      · rw [upd_other _ _ hji] at hj; rw [upd_other _ _ hji]; exact hI.va j t' hj
    · intro j t' hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · rw [upd_other _ _ hji] at hj; rw [upd_other _ _ hji]; exact hI.rd j t' hj
  · -- validate: `top` is still `t`, so `t` is not freed, and our hazard names it
    simp only [step, hpc]
    split
    · rename_i hc
      apply inv_pc hI
      · intro t' h; cases h
      · intro t' h
        cases h
        refine ⟨hI.va i t hpc, ?_⟩
        cases hf : s.freed t
        · rfl
        · have := hI.fr t hf; omega
    · apply inv_pc hI <;> intro t' h <;> cases h
  · -- readNext
    have ⟨_, hf⟩ := hI.rd i t hpc
    simp only [step, hpc, hf]
    apply inv_pc hI <;> intro t' h <;> cases h
  · -- cas
    simp only [step, hpc]
    split
    · rename_i hc
      subst hc
      refine ⟨?_, ?_, ?_, ?_, ?_, hI.ok⟩
      · intro x hx; dsimp only at hx ⊢; have := hI.fr x hx; omega
      · intro x hx
        dsimp only at hx ⊢
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · refine ⟨by omega, ?_⟩
          cases hf : s.freed s.c
          · rfl
          · have := hI.fr s.c hf; omega
        · have := hI.gb x hx; exact ⟨by omega, this.2⟩
      · dsimp only
        refine List.nodup_cons.2 ⟨fun h => ?_, hI.nd⟩
        have := (hI.gb _ h).1; omega
      · intro j t' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [upd_other _ _ hji] at hj; rw [upd_other _ _ hji]; exact hI.va j t' hj
      · intro j t' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [upd_other _ _ hji] at hj; rw [upd_other _ _ hji]; exact hI.rd j t' hj
    · apply inv_pc hI <;> intro t' h <;> cases h
  · -- collect: free only unprotected retired nodes
    simp only [step, hpc]
    refine ⟨?_, ?_, hI.nd.filter _, ?_, ?_, hI.ok⟩
    · intro x hx
      dsimp only at hx ⊢
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with hx | ⟨hx, -⟩
      · exact hI.fr x hx
      · exact (hI.gb x hx).1
    · intro x hx
      dsimp only at hx ⊢
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      have := hI.gb x hx.1
      refine ⟨this.1, ?_⟩
      simp [this.2, hx.2]
    · intro j t hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · rw [upd_other _ _ hji] at hj; exact hI.va j t hj
    · intro j t hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · rw [upd_other _ _ hji] at hj
        have ⟨hh, hf⟩ := hI.rd j t hj
        refine ⟨hh, ?_⟩
        simp [hf, mem_hazards hh]

theorem run_inv {n} {M : Nat} {s : State n} (hI : Inv s) (sched : List (Fin n)) :
    Inv (run true M s sched) := by
  induction sched generalizing s with
  | nil => exact hI
  | cons i is ih => exact ih (step_inv hI i)

/-- **Safety (with validation).** No use-after-free, for every number of
threads, every stack size and every schedule. -/
theorem hp_safe {n} (M : Nat) (sched : List (Fin n)) :
    (run true M (init n) sched).uaf = false :=
  (run_inv (init_inv n) sched).ok

/-- **Bounded garbage.** In every reachable state, a `collect` leaves at most
`n` retired nodes unfreed, however many threads have stalled. -/
theorem hp_bound {n} (M : Nat) (sched : List (Fin n)) (i : Fin n)
    (h : (run true M (init n) sched).pc i = .collect) :
    (step true M (run true M (init n) sched) i).garbage.length ≤ n := by
  have hI := run_inv (M := M) (init_inv n) sched
  generalize run true M (init n) sched = s at h hI ⊢
  simp only [step, h]
  have hsub : s.garbage.filter (fun x => decide (x ∈ hazards s)) ⊆ hazards s := by
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  exact Nat.le_trans (List.Nodup.length_le_of_subset (hI.nd.filter _) hsub) (hazards_length s)

/-- Liveness: running alone, a thread frees the node it pops. -/
theorem hp_reclaims : (run true 2 (init 2) (List.replicate 6 0)).freed 0 = true := by
  decide

/-! ## Without validation: a use-after-free -/

/-- **Validation is essential.** Thread 1 reads `top = node 0` but hasn't yet
published its hazard. Thread 0 pops node 0, finds no hazard naming it, and
frees it. Thread 1 then publishes its hazard (too late) and dereferences
node 0. -/
theorem no_validation_uaf :
    (run false 2 (init 2) [1, 0, 0, 0, 0, 0, 1, 1]).uaf = true := by
  decide

/-- The same schedule is harmless with validation: thread 1 re-reads `top`,
sees it has moved, and retries. -/
theorem validation_saves :
    (run true 2 (init 2) [1, 0, 0, 0, 0, 0, 0, 1, 1]).uaf = false :=
  hp_safe 2 _

end RustSafety.HazardPop
