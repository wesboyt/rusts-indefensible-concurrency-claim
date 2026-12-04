/-!
# Theorem 1: a lock-free Treiber stack has no static free point

The claim under examination (*The Rust Programming Language*, 1st edition,
Introduction, 2017; see `sources/2017/book-1st-ed-introduction.txt`):
Rust pursues safety, speed and concurrency "without having a garbage
collector", through compile-time checks with no runtime overhead.

Ownership/RAII reclamation frees an object at a point in the code of the
thread that owns it, decided by that thread alone. For the `pop` of a
lock-free Treiber stack, the owner of an unlinked node is the thread whose
CAS unlinked it. This file proves that **every** such policy is unsafe: for
any choice of when the popping thread frees the node it unlinked (any number
of its own steps after the CAS, possibly different per node), some
interleaving makes another thread dereference the freed node.

So safe reclamation must consult other threads' runtime state (epochs,
hazard pointers, reference counts), which is a runtime collection mechanism
rather than a compile-time ownership discipline.

## Model

* The heap maps node ids to cells; `none` means freed.
* `pop` is the textbook Treiber pop:
  `t := top; if t = null return; nx := t.next; if CAS(top, t, nx) ... else retry`.
* Reading `t.next` dereferences `t`; doing so when `t` is freed sets `uaf`.
* After its successful CAS, a thread frees `t` after `pol t` more of its own
  steps. `pol` is arbitrary: this is the "static free point".
* The scheduler is arbitrary (that is what lock-free code must tolerate).
-/

namespace RustSafety.Treiber

abbrev NodeId := Nat

inductive Ptr where
  | null
  | node (i : NodeId)
  deriving DecidableEq, Repr

structure Cell where
  next : Ptr
  deriving DecidableEq, Repr

/-- Program counter of a thread running `pop`. -/
inductive PC where
  | start
  /-- About to dereference `t` to read `t.next`. -/
  | readNext (t : NodeId)
  /-- About to `CAS(top, t, nx)`. -/
  | cas (t : NodeId) (nx : Ptr)
  /-- Has unlinked `t`; frees it after `k` more local steps. -/
  | delay (t : NodeId) (k : Nat)
  | done
  deriving DecidableEq, Repr

structure State (n : Nat) where
  top  : Ptr
  heap : NodeId → Option Cell
  pc   : Fin n → PC
  /-- Set when a thread dereferences a freed node (use-after-free). -/
  uaf  : Bool

/-- A static reclamation policy: how many of its own steps the popping thread
waits after unlinking node `t` before freeing it. -/
abbrev Policy := NodeId → Nat

def freeAt (h : NodeId → Option Cell) (t : NodeId) : NodeId → Option Cell :=
  fun j => if j = t then none else h j

def setPC {n : Nat} (pc : Fin n → PC) (i : Fin n) (p : PC) : Fin n → PC :=
  fun j => if j = i then p else pc j

@[simp] theorem setPC_same {n} (pc : Fin n → PC) (i : Fin n) (p : PC) :
    setPC pc i p i = p := by simp [setPC]

@[simp] theorem setPC_setPC {n} (pc : Fin n → PC) (i : Fin n) (p q : PC) :
    setPC (setPC pc i p) i q = setPC pc i q := by
  funext j; by_cases h : j = i <;> simp [setPC, h]

/-- One atomic step of thread `i`. -/
def step {n : Nat} (pol : Policy) (s : State n) (i : Fin n) : State n :=
  match s.pc i with
  | .start =>
    match s.top with
    | .null   => { s with pc := setPC s.pc i .done }
    | .node t => { s with pc := setPC s.pc i (.readNext t) }
  | .readNext t =>
    match s.heap t with
    | none   => { s with uaf := true, pc := setPC s.pc i .done }
    | some c => { s with pc := setPC s.pc i (.cas t c.next) }
  | .cas t nx =>
    if s.top = .node t then { s with top := nx, pc := setPC s.pc i (.delay t (pol t)) }
    else { s with pc := setPC s.pc i .start }
  | .delay t 0       => { s with heap := freeAt s.heap t, pc := setPC s.pc i .done }
  | .delay t (k + 1) => { s with pc := setPC s.pc i (.delay t k) }
  | .done => s

/-- Run a schedule: the list says which thread takes each step. -/
def run {n : Nat} (pol : Policy) (s : State n) : List (Fin n) → State n
  | []      => s
  | i :: is => run pol (step pol s i) is

theorem run_append {n} (pol : Policy) (s : State n) (l₁ l₂ : List (Fin n)) :
    run pol s (l₁ ++ l₂) = run pol (run pol s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

/-- A thread in `delay t k` that runs `k + 1` steps frees `t` and finishes,
touching nothing else. -/
theorem run_delay {n} (pol : Policy) (s : State n) (i : Fin n) (t k : Nat)
    (h : s.pc i = .delay t k) :
    run pol s (List.replicate (k + 1) i)
      = { s with heap := freeAt s.heap t, pc := setPC s.pc i .done } := by
  induction k generalizing s with
  | zero => simp [List.replicate, run, step, h]
  | succ k ih =>
    rw [List.replicate_succ, run]
    have hs : step pol s i = { s with pc := setPC s.pc i (.delay t k) } := by
      simp [step, h]
    rw [hs, ih _ (by simp)]
    simp

/-- Two threads; the stack holds node 0 on top of node 1. -/
def init : State 2 where
  top  := .node 0
  heap := fun j => if j = 0 then some ⟨.node 1⟩ else if j = 1 then some ⟨.null⟩ else none
  pc   := fun _ => .start
  uaf  := false

/-- The adversarial schedule. Thread 1 reads `top = node 0` and is preempted.
Thread 0 pops node 0 completely, including freeing it after `d` local steps.
Thread 1 resumes and dereferences node 0. -/
def schedule (d : Nat) : List (Fin 2) :=
  [1, 0, 0, 0] ++ List.replicate (d + 1) 0 ++ [1]

/-- **Theorem 1 (no static free point).** For every static reclamation
policy, the Treiber stack admits a use-after-free. -/
theorem static_free_uaf (pol : Policy) :
    (run pol init (schedule (pol 0))).uaf = true := by
  have hpre : run pol init [1, 0, 0, 0]
      = { init with top := .node 1,
                    pc := setPC (setPC init.pc 1 (.readNext 0)) 0 (.delay 0 (pol 0)) } := by
    simp only [run, step, init, setPC]
    simp
  unfold schedule
  rw [run_append, run_append, hpre, run_delay pol _ 0 0 (pol 0) (by simp)]
  simp [run, step, setPC, freeAt, init]

/-- Sanity check: the policy really does reclaim. Run alone, the popping
thread frees the node it unlinked, so the bug is not an artifact of a
policy that never frees. -/
theorem static_free_reclaims (pol : Policy) :
    (run pol init ([0, 0, 0] ++ List.replicate (pol 0 + 1) 0)).heap 0 = none := by
  have hpre : run pol init [0, 0, 0]
      = { init with top := .node 1, pc := setPC init.pc 0 (.delay 0 (pol 0)) } := by
    simp only [run, step, init, setPC]
    simp
  rw [run_append, hpre, run_delay pol _ 0 0 (pol 0) (by simp)]
  simp [freeAt]

end RustSafety.Treiber
