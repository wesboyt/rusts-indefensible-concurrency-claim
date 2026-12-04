/-!
# Theorem 3c (control): hazard pointers stay bounded under the same stall

Theorem 3 showed that one stalled thread makes epoch-based reclamation
accumulate garbage without bound. This file is the control. Hazard pointers
(Michael, 2004) survive the same stall with **bounded** garbage, so the
blow-up in Theorem 3 is specific to epochs, not to lock-free reclamation in
general.

This also supports Theorem 2's point: the scheme that does work still decides
what to free by inspecting every other thread's state at runtime (here, their
hazard slots). It is a runtime collection mechanism, not compile-time
ownership.

## Model (one hazard slot per thread, enough for a Treiber stack)

* `protect`: publish the node about to be accessed (the current top, which
  is the next node to be popped) in the thread's hazard slot;
* `retire`: put the popped node on the garbage list;
* `unprotect`: clear the slot (this completes an operation);
* `collect`: free every retired node that no hazard slot currently names.

## Results

* `collect_keeps_protected` (safety): a node named by some hazard slot is
  never freed.
* `collect_bound` (**Theorem 3c**): right after any `collect`, at most `n`
  retired nodes remain (`n` = number of threads). This holds in every
  reachable state, so it holds under any schedule, including ones in which
  any threads are stalled forever.
* `hazard_stall_bounded`: the scenario from Theorem 3b. Thread 0 protects a
  node and stalls; thread 1 completes `N` operations; at most 2 nodes are
  ever left unfreed, for every `N`.
-/

namespace RustSafety.Hazard

inductive Act where
  | protect
  | retire
  | unprotect
  | collect
  deriving DecidableEq, Repr

structure State (n : Nat) where
  /-- Each thread's hazard slot. -/
  hp      : Fin n → Option Nat
  /-- Retired, not yet freed node ids. -/
  garbage : List Nat
  /-- The next node to be popped; nodes are popped in id order. -/
  fresh   : Nat
  done    : Fin n → Nat

def upd {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

/-- The nodes currently named by some hazard slot. -/
def hazards {n : Nat} (s : State n) : List Nat := (List.finRange n).filterMap s.hp

theorem hazards_length {n} (s : State n) : (hazards s).length ≤ n := by
  unfold hazards
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

def step {n : Nat} (s : State n) : Fin n × Act → State n
  | (i, .protect)   => { s with hp := upd s.hp i (some s.fresh) }
  | (_, .retire)    => { s with garbage := s.fresh :: s.garbage, fresh := s.fresh + 1 }
  | (i, .unprotect) => { s with hp := upd s.hp i none, done := upd s.done i (s.done i + 1) }
  | (_, .collect)   => { s with garbage := s.garbage.filter (fun x => decide (x ∈ hazards s)) }

def run {n : Nat} (s : State n) : List (Fin n × Act) → State n
  | []      => s
  | a :: as => run (step s a) as

theorem run_append {n} (s : State n) (l₁ l₂ : List (Fin n × Act)) :
    run s (l₁ ++ l₂) = run (run s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a as ih => exact ih _

/-- Each node is retired at most once, and only nodes already popped are. -/
structure Inv {n : Nat} (s : State n) : Prop where
  nodup : s.garbage.Nodup
  lt    : ∀ x ∈ s.garbage, x < s.fresh

theorem step_inv {n} {s : State n} (hI : Inv s) (a : Fin n × Act) : Inv (step s a) := by
  obtain ⟨i, act⟩ := a
  cases act with
  | protect => exact ⟨hI.nodup, hI.lt⟩
  | unprotect => exact ⟨hI.nodup, hI.lt⟩
  | retire =>
    refine ⟨?_, ?_⟩
    · simp only [step, List.nodup_cons]
      exact ⟨fun h => Nat.lt_irrefl _ (hI.lt _ h), hI.nodup⟩
    · intro x hx
      simp only [step, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · omega
      · have := hI.lt x hx; omega
  | collect =>
    refine ⟨hI.nodup.filter _, ?_⟩
    intro x hx
    simp only [step, List.mem_filter] at hx
    exact hI.lt x hx.1

theorem run_inv {n} {s : State n} (hI : Inv s) (l : List (Fin n × Act)) : Inv (run s l) := by
  induction l generalizing s with
  | nil => exact hI
  | cons a as ih => exact ih (step_inv hI a)

/-- Safety: `collect` never frees a node that some hazard slot names. -/
theorem collect_keeps_protected {n} (s : State n) (i : Fin n) {x : Nat}
    (hx : x ∈ s.garbage) (hp : x ∈ hazards s) : x ∈ (step s (i, .collect)).garbage := by
  simp only [step, List.mem_filter, decide_eq_true_eq]
  exact ⟨hx, hp⟩

/-- **Theorem 3c (bounded garbage).** Right after any `collect`, at most `n`
retired nodes remain unfreed, whatever the other threads are doing and
whether or not any of them has stalled. -/
theorem collect_bound {n} (s : State n) (i : Fin n) (hI : Inv s) :
    (step s (i, .collect)).garbage.length ≤ n := by
  simp only [step]
  have hnd : (s.garbage.filter (fun x => decide (x ∈ hazards s))).Nodup := hI.nodup.filter _
  have hsub : s.garbage.filter (fun x => decide (x ∈ hazards s)) ⊆ hazards s := by
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  exact Nat.le_trans (List.Nodup.length_le_of_subset hnd hsub) (hazards_length s)

/-- One complete operation by thread `i` (protect top, retire it, unprotect),
followed by a collect. -/
def op {n : Nat} (i : Fin n) : List (Fin n × Act) :=
  [(i, .protect), (i, .retire), (i, .unprotect), (i, .collect)]

def ops {n : Nat} (i : Fin n) : Nat → List (Fin n × Act)
  | 0     => []
  | m + 1 => ops i m ++ op i

theorem ops_not {n} {k i : Fin n} (hik : i ≠ k) (m : Nat) : ∀ a ∈ ops i m, a.1 ≠ k := by
  induction m with
  | zero => simp [ops]
  | succ m ih =>
    intro a ha
    simp only [ops, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ih a ha
    · simp only [op, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact hik

theorem op_facts {n} (s : State n) (i : Fin n) (hI : Inv s) :
    Inv (run s (op i)) ∧ (run s (op i)).garbage.length ≤ n ∧
      (run s (op i)).done i = s.done i + 1 := by
  refine ⟨run_inv hI _, ?_, ?_⟩
  · simp only [op, run]
    exact collect_bound _ i (step_inv (step_inv (step_inv hI _) _) _)
  · simp [op, run, step, upd]

/-- Two threads, nothing protected, no garbage. -/
def init : State 2 where
  hp      := fun _ => none
  garbage := []
  fresh   := 0
  done    := fun _ => 0

/-- Thread 0 protects the top node (node 0) and is then descheduled forever. -/
def stalled : State 2 := step init (0, .protect)

theorem stalled_inv : Inv stalled := ⟨List.nodup_nil, by simp [stalled, step, init]⟩

/-- **The Theorem 3b scenario, under hazard pointers.** Thread 0 stalls while
protecting node 0. For every `N`, thread 1 completes `N` operations and at
most 2 retired nodes are left unfreed. Compare `Epoch.epoch_stall_unbounded`,
where at least `N` are left. -/
theorem hazard_stall_bounded (N : Nat) :
    ∃ sched : List (Fin 2 × Act),
      (∀ a ∈ sched, a.1 ≠ 0) ∧
      (run stalled sched).done 1 = N ∧
      (run stalled sched).garbage.length ≤ 2 := by
  refine ⟨ops 1 N, ops_not (by decide) N, ?_⟩
  suffices h : Inv (run stalled (ops 1 N)) ∧ (run stalled (ops 1 N)).done 1 = N ∧
      (run stalled (ops 1 N)).garbage.length ≤ 2 from h.2
  induction N with
  | zero => exact ⟨stalled_inv, by simp [ops, run, stalled, step, init], by simp [ops, run, stalled, step, init]⟩
  | succ m ih =>
    obtain ⟨I, d, -⟩ := ih
    simp only [ops, run_append]
    obtain ⟨I', g', d'⟩ := op_facts _ (1 : Fin 2) I
    exact ⟨I', by omega, g'⟩

/-- Sanity check: the stalled thread's protection is respected. Node 0 stays
unfreed, and it is the only node left after three operations. -/
theorem stalled_node_kept : (run stalled (ops 1 3)).garbage = [0] := by
  decide

end RustSafety.Hazard
