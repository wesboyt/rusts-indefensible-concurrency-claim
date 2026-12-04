/-!
# Theorem 2′: readers must write — for every protocol

The strongest objection to Theorem 2 was that its notion of "oblivious"
depends on how state is split: the model fixed the reader's code, let only the
remover free, and counted a thread's published data as part of its `pc`. A
scheme such as split reference counting keeps all coordination in shared
memory and lets the *last* holder free, so it could slip outside the
definition.

This file removes the definition altogether. There is no policy and no fixed
code. Every thread runs an arbitrary protocol: any local state, any reads and
writes of any shared addresses (metadata cells, reference counts, hazard
slots, epoch counters, version tags), compare-and-swap, and `free` by **any**
thread. The only thing fixed is what memory safety means: dereferencing a
freed node is an error.

## Results

* `silent_window_unsafe` (**Theorem 2′**): suppose a thread `j` goes through
  a *silent* stretch of steps (it changes no shared memory, frees nothing),
  after which it dereferences node `t`. If the other threads, running from the
  start of that stretch without `j`, can free `t`, then some schedule makes
  `j` dereference freed memory.
* `safe_blocks_on_silent_reader`: so in every safe protocol, while a reader
  is silently on its way to dereference `t`, no execution of the other threads
  frees `t`. Reclamation waits for the reader.
* `readers_must_write`: if the other threads can reclaim `t` without waiting
  for `j`, then every path by which `j` reaches a dereference of `t` contains a
  step that writes shared memory. Readers must communicate with reclaimers at
  runtime.

The proof is indistinguishability: a silent stretch leaves shared memory
exactly as it was, so the other threads cannot behave differently because of
it.

## Why this answers the objection

Split reference counting, hazard pointers, epochs, `Arc` and arc-swap all fit
the theorem, because in each the reader **writes** before dereferencing: it
increments a count, publishes a hazard, pins an epoch or records a debt. The
theorem says that write is unavoidable. That is the runtime cost the 2017
claim says compile-time checks avoid. `ArcSwap.lean` applies the theorem to
the naive atomic `Arc` load, whose window between loading the pointer and
incrementing the count is silent.
-/

namespace RustSafety.Protocol

/-- Shared memory: every address holds a natural number. -/
abbrev Mem := Nat → Nat

/-- What a thread does next, given its local state. Reads and dereferences
continue with the value read. -/
inductive Action (L : Type) where
  | read (a : Nat) (k : Nat → L)
  | write (a : Nat) (v : Nat) (next : L)
  | cas (a : Nat) (expected new : Nat) (ok fail : L)
  | free (x : Nat) (next : L)
  /-- Access node `x`. An error if `x` is freed. -/
  | deref (x : Nat) (next : L)
  | skip (next : L)

/-- A protocol: each thread's code, as a function of its own local state. -/
structure Protocol (n : Nat) (L : Type) where
  act : Fin n → L → Action L

structure State (n : Nat) (L : Type) where
  mem   : Mem
  freed : Nat → Bool
  loc   : Fin n → L
  /-- Set when a thread dereferences a freed node. -/
  uaf   : Bool

def updL {n : Nat} {L : Type} (f : Fin n → L) (i : Fin n) (l : L) : Fin n → L :=
  fun x => if x = i then l else f x

def updN (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => if b = a then v else f b

def updB (f : Nat → Bool) (a : Nat) (v : Bool) : Nat → Bool :=
  fun b => if b = a then v else f b

def step {n : Nat} {L : Type} (P : Protocol n L) (s : State n L) (i : Fin n) : State n L :=
  match P.act i (s.loc i) with
  | .read a k => { s with loc := updL s.loc i (k (s.mem a)) }
  | .write a v l => { s with mem := updN s.mem a v, loc := updL s.loc i l }
  | .cas a e v ok fail =>
    if s.mem a = e then { s with mem := updN s.mem a v, loc := updL s.loc i ok }
    else { s with loc := updL s.loc i fail }
  | .free x l => { s with freed := updB s.freed x true, loc := updL s.loc i l }
  | .deref x l =>
    if s.freed x then { s with uaf := true, loc := updL s.loc i l }
    else { s with loc := updL s.loc i l }
  | .skip l => { s with loc := updL s.loc i l }

def run {n : Nat} {L : Type} (P : Protocol n L) (s : State n L) : List (Fin n) → State n L
  | []      => s
  | i :: is => run P (step P s i) is

theorem run_append {n L} (P : Protocol n L) (s : State n L) (l₁ l₂ : List (Fin n)) :
    run P s (l₁ ++ l₂) = run P (run P s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

/-- A step is silent if it changes no shared state: memory, the freed set and
the error flag stay as they were. Reads, skips, failed CASes and dereferences
of live nodes are silent. -/
def Silent {n L} (P : Protocol n L) (s : State n L) (i : Fin n) : Prop :=
  (step P s i).mem = s.mem ∧ (step P s i).freed = s.freed ∧ (step P s i).uaf = s.uaf

/-- A step only ever changes the stepping thread's local state. -/
theorem step_loc_other {n L} (P : Protocol n L) (s : State n L) {i x : Fin n} (h : x ≠ i) :
    (step P s i).loc x = s.loc x := by
  unfold step
  split <;> (try split) <;> simp [updL, h]

/-- Two states that agree on everything shared and on every thread's local
state except `j`'s. -/
def Agree {n L} (j : Fin n) (s s' : State n L) : Prop :=
  s.mem = s'.mem ∧ s.freed = s'.freed ∧ s.uaf = s'.uaf ∧ ∀ x, x ≠ j → s.loc x = s'.loc x

/-- A thread other than `j` behaves identically in two states that agree
except on `j`, and leaves `j`'s local state alone. -/
theorem step_agree {n L} (P : Protocol n L) {j i : Fin n} (hij : i ≠ j)
    {s s' : State n L} (h : Agree j s s') :
    Agree j (step P s i) (step P s' i) ∧ (step P s' i).loc j = s'.loc j := by
  obtain ⟨m, f, l, u⟩ := s
  obtain ⟨m', f', l', u'⟩ := s'
  obtain ⟨hm, hf, hu, hl⟩ := h
  dsimp only at hm hf hu hl
  subst hm hf hu
  have hli : l i = l' i := hl i hij
  refine ⟨?_, step_loc_other P _ (Ne.symm hij)⟩
  unfold step
  dsimp only
  rw [← hli]
  have key : ∀ v : L, ∀ x, x ≠ j → updL l i v x = updL l' i v x := by
    intro v x hx
    by_cases hxi : x = i
    · simp [updL, hxi]
    · simp [updL, hxi, hl x hx]
  cases P.act i (l i) with
  | read a k => exact ⟨rfl, rfl, rfl, key _⟩
  | write a v nx => exact ⟨rfl, rfl, rfl, key _⟩
  | cas a e v ok fail =>
    by_cases hc : m a = e <;> simp only [hc, ite_true, ite_false] <;>
      exact ⟨rfl, rfl, rfl, key _⟩
  | free x nx => exact ⟨rfl, rfl, rfl, key _⟩
  | deref x nx =>
    by_cases hc : f x = true <;> simp only [hc, ite_true] <;>
      exact ⟨rfl, rfl, rfl, key _⟩
  | skip nx => exact ⟨rfl, rfl, rfl, key _⟩

theorem run_agree {n L} (P : Protocol n L) {j : Fin n} (τ : List (Fin n))
    (hτ : ∀ x ∈ τ, x ≠ j) : ∀ {s s' : State n L}, Agree j s s' →
      Agree j (run P s τ) (run P s' τ) ∧ (run P s' τ).loc j = s'.loc j := by
  induction τ with
  | nil => intro s s' h; exact ⟨h, rfl⟩
  | cons i is ih =>
    intro s s' h
    have hi : i ≠ j := hτ i (List.mem_cons_self ..)
    obtain ⟨h1, p1⟩ := step_agree P hi h
    obtain ⟨h2, p2⟩ := ih (fun x hx => hτ x (List.mem_cons_of_mem _ hx)) h1
    exact ⟨h2, p2.trans p1⟩

/-- A silent stretch of `j`'s own steps leaves a state that agrees with the
starting one except on `j`. -/
theorem silent_agree {n L} (P : Protocol n L) (s₀ : State n L) (j : Fin n) (k : Nat)
    (hsil : ∀ m, m < k → Silent P (run P s₀ (List.replicate m j)) j) :
    Agree j s₀ (run P s₀ (List.replicate k j)) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨hm, hf, hu, hl⟩ := ih (fun m hm => hsil m (by omega))
    obtain ⟨sm, sf, su⟩ := hsil k (by omega)
    have e : run P s₀ (List.replicate (k + 1) j)
        = step P (run P s₀ (List.replicate k j)) j := by
      rw [List.replicate_succ', run_append]; rfl
    rw [e]
    exact ⟨hm.trans sm.symm, hf.trans sf.symm, hu.trans su.symm,
      fun x hx => (hl x hx).trans (step_loc_other P _ hx).symm⟩

/-- **Theorem 2′.** Let thread `j` take `k` silent steps from `s₀`, after
which its next action dereferences node `t`. If the other threads, running
from `s₀` without `j`, free `t`, then the schedule "`j`'s silent steps, then
the others, then `j`" dereferences freed memory. This holds for every
protocol, every shared-memory layout and every choice of which thread frees. -/
theorem silent_window_unsafe {n L} (P : Protocol n L) (s₀ : State n L) (j : Fin n)
    (k t : Nat) (next : L)
    (hsil : ∀ m, m < k → Silent P (run P s₀ (List.replicate m j)) j)
    (hderef : P.act j ((run P s₀ (List.replicate k j)).loc j) = .deref t next)
    (τ : List (Fin n)) (hτ : ∀ x ∈ τ, x ≠ j) (hfree : (run P s₀ τ).freed t = true) :
    (run P s₀ (List.replicate k j ++ τ ++ [j])).uaf = true := by
  have hA := silent_agree P s₀ j k hsil
  obtain ⟨⟨-, hf, -, -⟩, hl⟩ := run_agree P τ hτ hA
  rw [run_append, run_append]
  generalize hs₁ : run P s₀ (List.replicate k j) = s₁ at hA hl hf hderef
  generalize run P s₁ τ = s₂ at hl hf
  have hfree' : s₂.freed t = true := by rw [← hf]; exact hfree
  simp only [run, step, hl, hderef, hfree', ite_true]

/-- A protocol is safe from `s₀` if no schedule ever dereferences freed
memory. -/
def SafeFrom {n L} (P : Protocol n L) (s₀ : State n L) : Prop :=
  ∀ sched, (run P s₀ sched).uaf = false

/-- **Reclamation waits for silent readers.** In a safe protocol, while a
reader is silently on its way to dereference `t`, no execution of the other
threads frees `t`. -/
theorem safe_blocks_on_silent_reader {n L} (P : Protocol n L) (s₀ : State n L)
    (hsafe : SafeFrom P s₀) (j : Fin n) (k t : Nat) (next : L)
    (hsil : ∀ m, m < k → Silent P (run P s₀ (List.replicate m j)) j)
    (hderef : P.act j ((run P s₀ (List.replicate k j)).loc j) = .deref t next)
    (τ : List (Fin n)) (hτ : ∀ x ∈ τ, x ≠ j) : (run P s₀ τ).freed t = false := by
  cases hft : (run P s₀ τ).freed t
  · rfl
  · have := silent_window_unsafe P s₀ j k t next hsil hderef τ hτ hft
    rw [hsafe] at this
    contradiction

/-- **Readers must write.** In a safe protocol where the other threads can
reclaim `t` without waiting for `j`, every path by which `j` reaches a
dereference of `t` contains a step that changes shared state. -/
theorem readers_must_write {n L} (P : Protocol n L) (s₀ : State n L)
    (hsafe : SafeFrom P s₀) (j : Fin n) (t : Nat)
    (τ : List (Fin n)) (hτ : ∀ x ∈ τ, x ≠ j) (hfree : (run P s₀ τ).freed t = true)
    (k : Nat) (next : L)
    (hderef : P.act j ((run P s₀ (List.replicate k j)).loc j) = .deref t next) :
    ∃ m, m < k ∧ ¬ Silent P (run P s₀ (List.replicate m j)) j := by
  refine Classical.byContradiction fun hne => ?_
  have hsil : ∀ m, m < k → Silent P (run P s₀ (List.replicate m j)) j :=
    fun m hm => Classical.byContradiction fun hns => hne ⟨m, hm, hns⟩
  have := safe_blocks_on_silent_reader P s₀ hsafe j k t next hsil hderef τ hτ
  rw [hfree] at this
  contradiction

end RustSafety.Protocol
