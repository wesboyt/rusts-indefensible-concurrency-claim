/-!
# Theorem 2: every safe, live reclamation policy is a runtime collector

Theorem 1 ruled out *fixed* free points. This file rules out every policy
whose decision to free ignores other threads, for any number of threads
`n ≥ 2` and any stack size. The remaining safe policies are runtime collectors
under the definition below.

## Model

The stack is the chain `node 0 → node 1 → … → node (M-1) → null`. `c` is the
index of the top node (`c ≥ M` means empty). Next pointers never change, so a
`pop` is: read `top = c`, dereference `c` to read its next pointer, then
`CAS(top, c, c+1)`. Node ids are never reused, so there is no ABA.

Threads **loop forever**:

1. `start`: read `top`;
2. `readNext t`: dereference `t`;
3. `cas t`: try to unlink `t`. On success, `t` goes on the thread's own
   retired list;
4. `reclaim`: the policy chooses which of the thread's retired nodes to free
   now;
5. back to `start`.

On an empty stack, a thread goes straight to `reclaim`, so a policy that frees
in batches can always flush its list. This covers immediate freeing, delayed
freeing, batching ("free once I have `R` retired nodes"), quarantines, epochs,
hazard pointers and scanning.

## Definition (runtime collector)

A policy decides, for thread `i` and a node `x` on `i`'s retired list, whether
to free `x` now. It may read the whole machine state.

* It is **oblivious** if its decision for thread `i` is the same in any two
  states that agree on the shared stack (`top`, which nodes are freed), the
  error flag and thread `i`'s own state (its `pc`, retired list and pop
  count). In other words, it never depends on what *other* threads are doing.
* A policy that is not oblivious is a **runtime collector**: deciding to free
  requires inspecting other threads' state at runtime.

A thread's `pc` stands for all of its state, including anything it publishes
for others to read (an epoch pin, a hazard slot). The file `HazardPop.lean`
models a hazard slot explicitly.

## Results

* `respects_safe`: a policy that frees `x` only when no thread is about to
  dereference `x` never causes a use-after-free (every `n`, every `M`, every
  schedule).
* `oblivious_unsafe` (**Theorem 2**): for every `n`, every `M ≥ 1` and any two
  distinct threads `i` and `j`, an oblivious policy under which `i`, running
  alone, eventually frees node 0 admits a use-after-free.
* Instances covered by Theorem 2: `eager_unsafe` (free at once, Theorem 1's
  static free point) and `batch_unsafe` (free in batches of 2).
* `scan_safe`, `scan_reclaims`, `scan_not_oblivious`: a root-scanning policy is
  safe and live, so by Theorem 2 it must be a runtime collector.
* `never_oblivious`, `never_safe`, `never_free_leaks`: never freeing is
  oblivious and safe but frees nothing, so the liveness hypothesis is
  necessary.
* `n ≥ 2` is necessary: with a single thread nobody else can hold a reference,
  and Theorem 2 needs `j ≠ i`.
-/

namespace RustSafety.Reclaim

inductive PC where
  | start
  /-- About to dereference node `t` (to read `t.next`). -/
  | readNext (t : Nat)
  /-- About to `CAS(top, t, t.next)`. -/
  | cas (t : Nat)
  /-- About to let the policy free some of this thread's retired nodes. -/
  | reclaim
  deriving DecidableEq, Repr

structure State (n : Nat) where
  /-- Index of the top node; the stack is empty when `c ≥ M`. -/
  c     : Nat
  freed : Nat → Bool
  pc    : Fin n → PC
  /-- Each thread's retired-but-not-freed nodes (thread-local). -/
  ret   : Fin n → List Nat
  /-- Number of successful pops per thread. -/
  pops  : Fin n → Nat
  /-- Set when a thread dereferences a freed node. -/
  uaf   : Bool

/-- A reclamation policy: in state `s`, may thread `i` free retired node `x`
now? -/
abbrev Policy (n : Nat) := State n → Fin n → Nat → Bool

def upd {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

@[simp] theorem upd_same {α n} (f : Fin n → α) (i : Fin n) (a : α) : upd f i a i = a := by
  simp [upd]

theorem upd_other {α n} (f : Fin n → α) {i j : Fin n} (a : α) (h : j ≠ i) :
    upd f i a j = f j := by
  simp [upd, h]

def freeAll (f : Nat → Bool) (l : List Nat) : Nat → Bool := fun x => f x || decide (x ∈ l)

def step {n : Nat} (M : Nat) (pol : Policy n) (s : State n) (i : Fin n) : State n :=
  match s.pc i with
  | .start =>
    if s.c < M then { s with pc := upd s.pc i (.readNext s.c) }
    else { s with pc := upd s.pc i .reclaim }
  | .readNext t =>
    if s.freed t then { s with uaf := true, pc := upd s.pc i .start }
    else { s with pc := upd s.pc i (.cas t) }
  | .cas t =>
    if s.c = t then
      { s with c := t + 1, ret := upd s.ret i (t :: s.ret i),
               pops := upd s.pops i (s.pops i + 1), pc := upd s.pc i .reclaim }
    else { s with pc := upd s.pc i .start }
  | .reclaim =>
    { s with freed := freeAll s.freed ((s.ret i).filter (pol s i)),
             ret := upd s.ret i ((s.ret i).filter (fun x => !pol s i x)),
             pc := upd s.pc i .start }

def run {n : Nat} (M : Nat) (pol : Policy n) (s : State n) : List (Fin n) → State n
  | []      => s
  | i :: is => run M pol (step M pol s i) is

theorem run_append {n} (M : Nat) (pol : Policy n) (s : State n) (l₁ l₂ : List (Fin n)) :
    run M pol s (l₁ ++ l₂) = run M pol (run M pol s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

/-- All threads at `start`, full stack, nothing retired or freed. -/
def init (n : Nat) : State n where
  c     := 0
  freed := fun _ => false
  pc    := fun _ => .start
  ret   := fun _ => []
  pops  := fun _ => 0
  uaf   := false

/-! ## A sufficient condition for safety -/

/-- The policy frees `x` only when no thread is about to dereference `x`. -/
def Respects {n : Nat} (pol : Policy n) : Prop :=
  ∀ s i x, pol s i x = true → ∀ j, s.pc j ≠ .readNext x

structure Inv {n : Nat} (s : State n) : Prop where
  fr : ∀ x, s.freed x = true → x < s.c
  rt : ∀ i x, x ∈ s.ret i → x < s.c
  rd : ∀ j t, s.pc j = .readNext t → s.freed t = false
  ok : s.uaf = false

theorem inv_pc {n} {s : State n} (hI : Inv s) (i : Fin n) (p : PC)
    (hrd : ∀ t, p = .readNext t → s.freed t = false) :
    Inv { s with pc := upd s.pc i p } := by
  refine ⟨hI.fr, hI.rt, ?_, hI.ok⟩
  intro j t hj
  dsimp only at hj ⊢
  by_cases hji : j = i
  · subst hji; simp only [upd_same] at hj; exact hrd t hj
  · rw [upd_other _ _ hji] at hj; exact hI.rd j t hj

theorem init_inv (n : Nat) : Inv (init n) := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp [init]

theorem step_inv {n} {M : Nat} {pol : Policy n} (hp : Respects pol) {s : State n}
    (hI : Inv s) (i : Fin n) : Inv (step M pol s i) := by
  rcases hpc : s.pc i with _ | t | t | _
  · -- start
    simp only [step, hpc]
    split
    · apply inv_pc hI
      intro t h; cases h
      cases hf : s.freed s.c
      · rfl
      · exact absurd (hI.fr _ hf) (Nat.lt_irrefl _)
    · apply inv_pc hI; intro t h; cases h
  · -- readNext
    have hf := hI.rd i t hpc
    simp only [step, hpc, hf]
    apply inv_pc hI; intro t' h; cases h
  · -- cas
    simp only [step, hpc]
    split
    · rename_i hc
      subst hc
      refine ⟨?_, ?_, ?_, hI.ok⟩
      · intro x hx; dsimp only at hx ⊢; have := hI.fr x hx; omega
      · intro j x hx
        dsimp only at hx ⊢
        by_cases hji : j = i
        · subst hji
          simp only [upd_same, List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := hI.rt j x hx; omega
        · rw [upd_other _ _ hji] at hx; have := hI.rt j x hx; omega
      · intro j t' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [upd_other _ _ hji] at hj; exact hI.rd j t' hj
    · apply inv_pc hI; intro t' h; cases h
  · -- reclaim
    simp only [step, hpc]
    refine ⟨?_, ?_, ?_, hI.ok⟩
    · intro x hx
      dsimp only at hx ⊢
      simp only [freeAll, Bool.or_eq_true, decide_eq_true_eq, List.mem_filter] at hx
      rcases hx with hx | ⟨hx, -⟩
      · exact hI.fr x hx
      · exact hI.rt i x hx
    · intro j x hx
      dsimp only at hx ⊢
      by_cases hji : j = i
      · subst hji; simp only [upd_same, List.mem_filter] at hx; exact hI.rt j x hx.1
      · rw [upd_other _ _ hji] at hx; exact hI.rt j x hx
    · intro j t hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · rw [upd_other _ _ hji] at hj
        have hf := hI.rd j t hj
        simp only [freeAll, hf, Bool.false_or, decide_eq_false_iff_not, List.mem_filter, not_and]
        intro _ hpol
        exact hp s i t hpol j hj

/-- **Safety.** A policy that respects pending dereferences never causes a
use-after-free, for any number of threads, any stack size and every
schedule. -/
theorem respects_safe {n} (M : Nat) (pol : Policy n) (hp : Respects pol)
    (sched : List (Fin n)) : (run M pol (init n) sched).uaf = false := by
  suffices h : ∀ s, Inv s → Inv (run M pol s sched) from (h _ (init_inv n)).ok
  induction sched with
  | nil => intro s hs; exact hs
  | cons i is ih => intro s hs; exact ih _ (step_inv hp hs i)

/-! ## Theorem 2 -/

/-- The policy never looks at other threads. -/
def Oblivious {n : Nat} (pol : Policy n) : Prop :=
  ∀ (s s' : State n) (i : Fin n), s.c = s'.c → s.freed = s'.freed → s.uaf = s'.uaf →
    s.pc i = s'.pc i → s.ret i = s'.ret i → s.pops i = s'.pops i →
    ∀ x, pol s i x = pol s' i x

/-- Liveness in isolation: thread `i`, running alone on a stack of `M` nodes,
eventually frees node 0. -/
def SoloReclaims {n : Nat} (M : Nat) (pol : Policy n) (i : Fin n) : Prop :=
  ∃ m, (run M pol (init n) (List.replicate m i)).freed 0 = true

/-- Two states that look the same to thread `i`. -/
def Agree {n : Nat} (i : Fin n) (s s' : State n) : Prop :=
  s.c = s'.c ∧ s.freed = s'.freed ∧ s.uaf = s'.uaf ∧
    s.pc i = s'.pc i ∧ s.ret i = s'.ret i ∧ s.pops i = s'.pops i

/-- Under an oblivious policy, thread `i` behaves the same in two states that
look the same to it, and it never touches another thread's `pc`. -/
theorem step_agree {n M} {pol : Policy n} (ob : Oblivious pol) {i j : Fin n} (hij : j ≠ i)
    {s s' : State n} (h : Agree i s s') :
    Agree i (step M pol s i) (step M pol s' i) ∧ (step M pol s' i).pc j = s'.pc j := by
  obtain ⟨c, f, pc, ret, pops, u⟩ := s
  obtain ⟨c', f', pc', ret', pops', u'⟩ := s'
  obtain ⟨hc, hf, hu, hp, hr, hn⟩ := h
  dsimp only at hc hf hu hp hr hn
  subst hc hf hu
  have hpol : pol ⟨c, f, pc', ret', pops', u⟩ i = pol ⟨c, f, pc, ret, pops, u⟩ i :=
    funext fun x => (ob ⟨c, f, pc, ret, pops, u⟩ ⟨c, f, pc', ret', pops', u⟩ i rfl rfl rfl hp hr hn x).symm
  unfold step
  dsimp only
  rw [← hp, ← hr, ← hn, hpol]
  rcases hpc : pc i with _ | t | t | _
  · by_cases h : c < M <;> simp [h, Agree, upd_other _ _ hij, hr, hn]
  · by_cases h : f t = true <;> simp [h, Agree, upd_other _ _ hij, hr, hn]
  · by_cases h : c = t <;> simp [h, Agree, upd_other _ _ hij, hr, hn]
  · simp [Agree, upd_other _ _ hij, hr, hn]

theorem run_agree {n M} {pol : Policy n} (ob : Oblivious pol) {i j : Fin n} (hij : j ≠ i)
    (m : Nat) : ∀ {s s' : State n}, Agree i s s' →
      Agree i (run M pol s (List.replicate m i)) (run M pol s' (List.replicate m i)) ∧
        (run M pol s' (List.replicate m i)).pc j = s'.pc j := by
  induction m with
  | zero => intro s s' h; exact ⟨h, rfl⟩
  | succ m ih =>
    intro s s' h
    obtain ⟨h1, p1⟩ := step_agree (M := M) ob hij h
    obtain ⟨h2, p2⟩ := ih h1
    simp only [List.replicate_succ, run]
    exact ⟨h2, p2.trans p1⟩

/-- **Theorem 2.** For any number of threads, any non-empty stack and any two
distinct threads `i` (remover) and `j` (reader): every oblivious policy under
which `i`, running alone, eventually frees node 0 admits a use-after-free.
So every safe policy that reclaims at all is a runtime collector. -/
theorem oblivious_unsafe {n : Nat} (M : Nat) (hM : 0 < M) (pol : Policy n)
    (i j : Fin n) (hij : j ≠ i) (ob : Oblivious pol) (live : SoloReclaims M pol i) :
    ∃ sched, (run M pol (init n) sched).uaf = true := by
  obtain ⟨m, hm⟩ := live
  refine ⟨j :: (List.replicate m i ++ [j]), ?_⟩
  -- the reader reads `top = node 0` and is preempted
  have hA : Agree i (init n) (step M pol (init n) j) := by
    simp [Agree, step, init, hM, upd, Ne.symm hij]
  have h1 : (step M pol (init n) j).pc j = .readNext 0 := by
    simp [step, init, hM]
  -- the remover runs exactly as it would alone, and frees node 0
  obtain ⟨⟨-, hf, -⟩, hp1⟩ := run_agree (M := M) ob hij m hA
  have e : run M pol (init n) (j :: (List.replicate m i ++ [j]))
      = step M pol (run M pol (step M pol (init n) j) (List.replicate m i)) j := by
    rw [run, run_append]; rfl
  rw [e]
  -- the reader resumes and dereferences node 0
  generalize run M pol (step M pol (init n) j) (List.replicate m i) = s at hf hp1
  rw [h1] at hp1
  have hfree : s.freed 0 = true := by rw [← hf]; exact hm
  simp [step, hp1, hfree]

/-! ## Instances of Theorem 2 -/

/-- Free every retired node at once: the static free point of Theorem 1. -/
def eagerPol (n : Nat) : Policy n := fun _ _ _ => true

theorem eager_unsafe : ∃ sched, (run 2 (eagerPol 2) (init 2) sched).uaf = true :=
  oblivious_unsafe 2 (by decide) _ 0 1 (by decide) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
    ⟨4, by decide⟩

/-- Free in batches: once a thread holds `R` retired nodes, free them all. -/
def batchPol (n R : Nat) : Policy n := fun s i _ => decide (R ≤ (s.ret i).length)

theorem batch_oblivious (n R : Nat) : Oblivious (batchPol n R) := by
  intro s s' i _ _ _ _ hr _ x
  simp [batchPol, hr]

theorem batch_unsafe : ∃ sched, (run 2 (batchPol 2 2) (init 2) sched).uaf = true :=
  oblivious_unsafe 2 (by decide) _ 0 1 (by decide) (batch_oblivious 2 2) ⟨8, by decide⟩

/-! ## The scan policy: a runtime collector that is safe and live -/

/-- Free `x` once no thread is about to dereference it: a root scan over
every thread's state. -/
def scanPol (n : Nat) : Policy n :=
  fun s _ x => decide (∀ j, s.pc j ≠ .readNext x)

theorem scan_respects (n : Nat) : Respects (scanPol n) := by
  intro s i x h j
  simp only [scanPol, decide_eq_true_eq] at h
  exact h j

theorem scan_safe {n} (M : Nat) (sched : List (Fin n)) :
    (run M (scanPol n) (init n) sched).uaf = false :=
  respects_safe M _ (scan_respects n) sched

theorem scan_reclaims : SoloReclaims 2 (scanPol 2) 0 := ⟨4, by decide⟩

/-- The scan policy is safe and live, so by Theorem 2 it cannot be oblivious:
it is a runtime collector. -/
theorem scan_not_oblivious : ¬ Oblivious (scanPol 2) := by
  intro ob
  obtain ⟨sched, h⟩ := oblivious_unsafe 2 (by decide) _ 0 1 (by decide) ob scan_reclaims
  rw [scan_safe] at h
  contradiction

/-! ## The liveness hypothesis is necessary -/

def neverPol (n : Nat) : Policy n := fun _ _ _ => false

theorem never_oblivious (n : Nat) : Oblivious (neverPol n) := by
  intro _ _ _ _ _ _ _ _ _ _; rfl

theorem never_safe {n} (M : Nat) (sched : List (Fin n)) :
    (run M (neverPol n) (init n) sched).uaf = false :=
  respects_safe M _ (by intro _ _ _ h; cases h) sched

theorem never_free_leaks {n} (M : Nat) (sched : List (Fin n)) :
    (run M (neverPol n) (init n) sched).freed = fun _ => false := by
  suffices h : ∀ s : State n, s.freed = (fun _ => false) →
      (run M (neverPol n) s sched).freed = fun _ => false from h _ rfl
  induction sched with
  | nil => intro s hs; exact hs
  | cons i is ih =>
    intro s hs
    apply ih
    rcases hpc : s.pc i with _ | t | t | _ <;> simp only [step, hpc]
    · split <;> exact hs
    · split <;> exact hs
    · split <;> exact hs
    · funext x; simp [freeAll, neverPol, hs]

end RustSafety.Reclaim
