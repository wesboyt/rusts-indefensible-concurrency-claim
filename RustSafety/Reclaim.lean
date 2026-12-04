/-!
# Theorem 2: every safe, live reclamation policy is a runtime collector

Theorem 1 ruled out *fixed* free points. This file rules out every policy
whose decision to free ignores other threads, and shows the remaining safe
policies are runtime collectors under the definition below.

## Definition (runtime collector)

A reclamation policy decides, at each step after a thread has unlinked node
`t`, whether that thread frees `t` now. The decision may read the whole
machine state.

* The policy is **oblivious** if its decision for thread `i` is the same in any
  two states that agree on the shared stack (`top`, which nodes are freed),
  the error flag, and thread `i`'s own state. In other words, it never depends
  on what *other* threads are doing.
* A policy that is not oblivious is a **runtime collector**: deciding to free
  requires inspecting other threads' state at runtime. Epoch pins and hazard
  slots are exactly such state. Scanning thread states for references is the
  root scan of a tracing collector.

In this model a thread's `pc` stands for all of that thread's state, including
anything it publishes for others to read (an epoch pin, a hazard slot). A
policy that reads such published data is reading other threads' state.

## Results

* `respects_safe`: any policy that frees `t` only when no thread is about to
  dereference `t` never produces a use-after-free, under every schedule, for
  any number of threads and any stack size.
* `scan_safe` and `scan_reclaims`: the "scan other threads" policy is safe and
  frees memory when run alone. So safe, live policies exist.
* `oblivious_unsafe` (**Theorem 2**): every oblivious policy that frees memory
  when the remover runs alone admits a use-after-free.
* `scan_not_oblivious`: as a consequence, the scan policy must be a runtime
  collector.
* `never_free_leaks`: the never-free policy is oblivious and safe but frees
  nothing. The liveness hypothesis in Theorem 2 can't be dropped.

## Model

The stack is the chain `node 0 → node 1 → … → node (M-1) → null`. `c` is the
index of the top node (`c ≥ M` means empty). Next pointers never change, so
`pop` is: read `top = c`, dereference `c` to read its next pointer, then
`CAS(top, c, c+1)`. Node ids are never reused, so there is no ABA.
-/

namespace RustSafety.Reclaim

inductive PC where
  | start
  /-- About to dereference node `t` (to read `t.next`). -/
  | readNext (t : Nat)
  /-- About to `CAS(top, t, t.next)`. -/
  | cas (t : Nat)
  /-- Unlinked `t`; `k` steps have passed since, without freeing it. -/
  | retired (t : Nat) (k : Nat)
  | done
  deriving DecidableEq, Repr

structure State (n : Nat) where
  /-- Index of the top node; the stack is empty when `c ≥ M`. -/
  c     : Nat
  freed : Nat → Bool
  pc    : Fin n → PC
  /-- Set when a thread dereferences a freed node. -/
  uaf   : Bool

/-- A reclamation policy: in state `s`, thread `i` holding retired node `t`
for `k` steps decides whether to free it now. -/
abbrev Policy (n : Nat) := State n → Fin n → Nat → Nat → Bool

def setPC {n : Nat} (pc : Fin n → PC) (i : Fin n) (p : PC) : Fin n → PC :=
  fun j => if j = i then p else pc j

def setF (f : Nat → Bool) (t : Nat) : Nat → Bool :=
  fun j => if j = t then true else f j

@[simp] theorem setPC_same {n} (pc : Fin n → PC) (i : Fin n) (p : PC) :
    setPC pc i p i = p := by simp [setPC]

theorem setPC_other {n} (pc : Fin n → PC) {i j : Fin n} (p : PC) (h : j ≠ i) :
    setPC pc i p j = pc j := by simp [setPC, h]

def step {n : Nat} (M : Nat) (pol : Policy n) (s : State n) (i : Fin n) : State n :=
  match s.pc i with
  | .start =>
    if s.c < M then { s with pc := setPC s.pc i (.readNext s.c) }
    else { s with pc := setPC s.pc i .done }
  | .readNext t =>
    if s.freed t then { s with uaf := true, pc := setPC s.pc i .done }
    else { s with pc := setPC s.pc i (.cas t) }
  | .cas t =>
    if s.c = t then { s with c := t + 1, pc := setPC s.pc i (.retired t 0) }
    else { s with pc := setPC s.pc i .start }
  | .retired t k =>
    if pol s i t k then { s with freed := setF s.freed t, pc := setPC s.pc i .done }
    else { s with pc := setPC s.pc i (.retired t (k + 1)) }
  | .done => s

def run {n : Nat} (M : Nat) (pol : Policy n) (s : State n) : List (Fin n) → State n
  | []      => s
  | i :: is => run M pol (step M pol s i) is

theorem run_append {n} (M : Nat) (pol : Policy n) (s : State n) (l₁ l₂ : List (Fin n)) :
    run M pol s (l₁ ++ l₂) = run M pol (run M pol s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

/-- All threads at `start`, full stack, nothing freed. -/
def init (n : Nat) : State n where
  c     := 0
  freed := fun _ => false
  pc    := fun _ => .start
  uaf   := false

/-! ## A sufficient condition for safety -/

/-- The policy frees `t` only when no thread is about to dereference `t`. -/
def Respects {n : Nat} (pol : Policy n) : Prop :=
  ∀ s i t k, pol s i t k = true → ∀ j, s.pc j ≠ .readNext t

structure Inv {n : Nat} (s : State n) : Prop where
  /-- Freed nodes are all behind the top. -/
  fr : ∀ j, s.freed j = true → j < s.c
  /-- A node about to be dereferenced is not freed. -/
  rd : ∀ i t, s.pc i = .readNext t → s.freed t = false
  /-- A retired node is behind the top. -/
  rt : ∀ i t k, s.pc i = .retired t k → t < s.c
  ok : s.uaf = false

theorem inv_setPC {n} {s : State n} (hI : Inv s) (i : Fin n) (p : PC)
    (hrd : ∀ t, p = .readNext t → s.freed t = false)
    (hrt : ∀ t k, p = .retired t k → t < s.c) :
    Inv { s with pc := setPC s.pc i p } := by
  refine ⟨hI.fr, ?_, ?_, hI.ok⟩
  · intro j t hj
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; simp only [setPC_same] at hj; exact hrd t hj
    · rw [setPC_other _ _ hji] at hj; exact hI.rd j t hj
  · intro j t k hj
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; simp only [setPC_same] at hj; exact hrt t k hj
    · rw [setPC_other _ _ hji] at hj; exact hI.rt j t k hj

theorem init_inv (n : Nat) : Inv (init n) := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp [init]

theorem step_inv {n} {M : Nat} {pol : Policy n} (hp : Respects pol) {s : State n}
    (hI : Inv s) (i : Fin n) : Inv (step M pol s i) := by
  rcases hpc : s.pc i with _ | t | t | ⟨t, k⟩ | _
  · -- start
    simp only [step, hpc]
    split
    · apply inv_setPC hI
      · intro t h; cases h
        cases hf : s.freed s.c
        · rfl
        · exact absurd (hI.fr _ hf) (Nat.lt_irrefl _)
      · intro t k h; cases h
    · apply inv_setPC hI <;> intros <;> contradiction
  · -- readNext
    simp only [step, hpc]
    have hf := hI.rd i t hpc
    simp only [hf]
    apply inv_setPC hI <;> intros <;> contradiction
  · -- cas
    simp only [step, hpc]
    split
    · rename_i hc
      subst hc
      refine ⟨?_, ?_, ?_, hI.ok⟩
      · intro j hj; dsimp only at hj ⊢; have := hI.fr j hj; omega
      · intro j t' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [setPC_other _ _ hji] at hj; exact hI.rd j t' hj
      · intro j t' k hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp only [setPC_same, PC.retired.injEq] at hj; omega
        · rw [setPC_other _ _ hji] at hj; have := hI.rt j t' k hj; omega
    · apply inv_setPC hI <;> intros <;> contradiction
  · -- retired
    simp only [step, hpc]
    split
    · rename_i hpol
      have hnone := hp s i t k hpol
      refine ⟨?_, ?_, ?_, hI.ok⟩
      · intro j hj
        dsimp only at hj ⊢
        by_cases hjt : j = t
        · subst hjt; exact hI.rt i j k hpc
        · simp only [setF, hjt, ite_false] at hj; exact hI.fr j hj
      · intro j t' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [setPC_other _ _ hji] at hj
          have ht' : t' ≠ t := by
            intro h; subst h; exact hnone j hj
          simp only [setF, ht', ite_false]; exact hI.rd j t' hj
      · intro j t' k' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [setPC_other _ _ hji] at hj; exact hI.rt j t' k' hj
    · apply inv_setPC hI
      · intros; contradiction
      · intro t' k' h; cases h; exact hI.rt i t k hpc
  · -- done
    simp only [step, hpc]; exact hI

/-- **Safety.** A policy that respects pending dereferences never produces a
use-after-free, for any number of threads, any stack size, and every
schedule. -/
theorem respects_safe {n} (M : Nat) (pol : Policy n) (hp : Respects pol)
    (sched : List (Fin n)) : (run M pol (init n) sched).uaf = false := by
  suffices h : ∀ s, Inv s → Inv (run M pol s sched) from (h _ (init_inv n)).ok
  induction sched with
  | nil => intro s hs; exact hs
  | cons i is ih => intro s hs; exact ih _ (step_inv hp hs i)

/-! ## The scan policy: a runtime collector that is safe and live -/

/-- Free `t` once no thread is about to dereference it. This is a root scan
over every thread's state. -/
def scanPol (n : Nat) : Policy n :=
  fun s _ t _ => decide (∀ j, s.pc j ≠ .readNext t)

theorem scan_respects (n : Nat) : Respects (scanPol n) := by
  intro s i t k h j
  simp only [scanPol, decide_eq_true_eq] at h
  exact h j

theorem scan_safe {n} (M : Nat) (sched : List (Fin n)) :
    (run M (scanPol n) (init n) sched).uaf = false :=
  respects_safe M _ (scan_respects n) sched

/-! ## Theorem 2 -/

/-- The policy never looks at other threads: for thread `i` it decides the
same way in any two states that agree on the shared stack, the error flag and
thread `i`'s own state. -/
def Oblivious {n : Nat} (pol : Policy n) : Prop :=
  ∀ (s s' : State n) (i : Fin n), s.c = s'.c → s.freed = s'.freed → s.uaf = s'.uaf →
    s.pc i = s'.pc i → ∀ t k, pol s i t k = pol s' i t k

/-- Liveness in isolation: in the two-thread, two-node stack, if thread 0
runs alone it eventually frees the node it popped. -/
def SoloReclaims (pol : Policy 2) : Prop :=
  ∃ m, (run 2 pol (init 2) (List.replicate m 0)).freed 0 = true

theorem scan_reclaims : SoloReclaims (scanPol 2) := ⟨4, by decide⟩

/-- Two states that agree on everything except thread 1's `pc`. -/
def Agree (s s' : State 2) : Prop :=
  s.c = s'.c ∧ s.freed = s'.freed ∧ s.uaf = s'.uaf ∧ s.pc 0 = s'.pc 0

/-- Under an oblivious policy, thread 0 behaves the same in two states that
differ only in thread 1's `pc`, and it never touches thread 1's `pc`. -/
theorem step_agree {pol : Policy 2} (ob : Oblivious pol) {s s' : State 2}
    (h : Agree s s') : Agree (step 2 pol s 0) (step 2 pol s' 0) ∧
      (step 2 pol s' 0).pc 1 = s'.pc 1 := by
  obtain ⟨c, f, pc, u⟩ := s
  obtain ⟨c', f', pc', u'⟩ := s'
  obtain ⟨hc, hf, hu, hp⟩ := h
  dsimp only at hc hf hu hp
  subst hc hf hu
  have hpol := ob ⟨c, f, pc, u⟩ ⟨c, f, pc', u⟩ 0 rfl rfl rfl hp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold step
  dsimp only
  rw [← hp]
  rcases hpc : pc 0 with _ | t | t | ⟨t, k⟩ | _
  · by_cases h : c < 2 <;> simp [h, Agree, setPC_other _ _ h10]
  · by_cases h : f t = true <;> simp [h, Agree, setPC_other _ _ h10]
  · by_cases h : c = t <;> simp [h, Agree, setPC_other _ _ h10]
  · dsimp only
    rw [hpol t k]
    by_cases h : pol ⟨c, f, pc', u⟩ 0 t k = true <;> simp [h, Agree, setPC_other _ _ h10]
  · simp [Agree, hp]

theorem run_agree {pol : Policy 2} (ob : Oblivious pol) (m : Nat) :
    ∀ {s s' : State 2}, Agree s s' →
      Agree (run 2 pol s (List.replicate m 0)) (run 2 pol s' (List.replicate m 0)) ∧
        (run 2 pol s' (List.replicate m 0)).pc 1 = s'.pc 1 := by
  induction m with
  | zero => intro s s' h; exact ⟨h, rfl⟩
  | succ m ih =>
    intro s s' h
    obtain ⟨h1, p1⟩ := step_agree ob h
    obtain ⟨h2, p2⟩ := ih h1
    simp only [List.replicate_succ, run]
    exact ⟨h2, p2.trans p1⟩

/-- **Theorem 2.** Every oblivious reclamation policy that frees memory when
the remover runs alone admits a use-after-free. So every safe policy that
reclaims at all is a runtime collector: it must inspect other threads'
state. -/
theorem oblivious_unsafe (pol : Policy 2) (ob : Oblivious pol) (live : SoloReclaims pol) :
    ∃ sched, (run 2 pol (init 2) sched).uaf = true := by
  obtain ⟨m, hm⟩ := live
  refine ⟨1 :: (List.replicate m 0 ++ [1]), ?_⟩
  -- thread 1 reads `top = node 0` and is preempted
  have hA : Agree (init 2) (step 2 pol (init 2) 1) := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp [step, init, setPC]
  have h1 : (step 2 pol (init 2) 1).pc 1 = .readNext 0 := by
    simp [step, init, setPC]
  -- thread 0 runs exactly as it would alone, and frees node 0
  obtain ⟨⟨-, hf, -, -⟩, hp1⟩ := run_agree ob m hA
  have e : run 2 pol (init 2) (1 :: (List.replicate m 0 ++ [1]))
      = step 2 pol (run 2 pol (step 2 pol (init 2) 1) (List.replicate m 0)) 1 := by
    rw [run, run_append]; rfl
  rw [e]
  -- thread 1 resumes and dereferences node 0
  generalize run 2 pol (step 2 pol (init 2) 1) (List.replicate m 0) = s at hf hp1
  rw [h1] at hp1
  have hfree : s.freed 0 = true := by rw [← hf]; exact hm
  simp [step, hp1, hfree]

/-- The scan policy is safe and live, so by Theorem 2 it cannot be
oblivious: it is a runtime collector. -/
theorem scan_not_oblivious : ¬ Oblivious (scanPol 2) := by
  intro ob
  obtain ⟨sched, h⟩ := oblivious_unsafe _ ob scan_reclaims
  rw [scan_safe] at h
  contradiction

/-! ## The liveness hypothesis is necessary -/

def neverPol (n : Nat) : Policy n := fun _ _ _ _ => false

theorem never_oblivious (n : Nat) : Oblivious (neverPol n) := by
  intro _ _ _ _ _ _ _ _ _; rfl

theorem never_safe {n} (M : Nat) (sched : List (Fin n)) :
    (run M (neverPol n) (init n) sched).uaf = false :=
  respects_safe M _ (by intro _ _ _ _ h; cases h) sched

theorem never_free_leaks {n} (M : Nat) (sched : List (Fin n)) :
    (run M (neverPol n) (init n) sched).freed = fun _ => false := by
  suffices h : ∀ s : State n, s.freed = (fun _ => false) →
      (run M (neverPol n) s sched).freed = fun _ => false from h _ rfl
  induction sched with
  | nil => intro s hs; exact hs
  | cons i is ih =>
    intro s hs
    apply ih
    rcases hpc : s.pc i with _ | t | t | ⟨t, k⟩ | _ <;> simp only [step, hpc, neverPol] <;>
      (try split) <;> simpa using hs

end RustSafety.Reclaim
