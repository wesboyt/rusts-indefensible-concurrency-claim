/-!
# The 2017 data race: `MutexGuard<Cell<i32>>` was `Sync` (rust-lang/rust#41622)

The claim under test (*The Rust Programming Language*, 1st edition,
Introduction, 2017; `sources/2017/book-1st-ed-introduction.txt`): Rust's
compile-time checks achieve safety "while eliminating all data races".

Issue rust-lang/rust#41622, opened 29 April 2017 and closed 3 May 2017, showed
a safe program (using `Mutex`, `Cell` and `rayon::join`) in which two threads
race on one `Cell`. The cause: the standard library made `MutexGuard<T>`
`Sync` whenever `T: Send`, so a shared reference to a guard over a `Cell`
could be sent to another thread. The fix made it `Sync` only when `T: Sync`.

## Model

* `Ty`: the types involved: integers, `Cell<T>`, `Mutex<T>`, `MutexGuard<T>`
  and shared references `&T`.
* `send` and `sync`: the auto-trait rules, parameterised by `Rules`. The
  2017 rule and the fixed rule differ only for `MutexGuard`.
* `sharedMut T`: through a shared `&T`, can a thread mutate memory without
  synchronising? `Cell` allows it. `Mutex` doesn't, since access requires the
  lock. A guard gives the access its contents allow, without locking again.
* What `Sync` is for: if `T: Sync`, sharing `&T` across threads must not allow
  unsynchronised mutation (`SyncSound`).

## Results

* `rules2017_unsound`: under the 2017 rules, `MutexGuard<Cell<i32>>` is `Sync`
  yet allows unsynchronised shared mutation.
* `fixed_sound`: under the fixed rules, no `Sync` type allows it (proved for
  every type, by induction).
* `issue_41622_typechecks` / `issue_41622_rejected_after_fix`: the closure
  capture in the issue's program (`&MutexGuard<Cell<i32>>`) satisfies `Send`
  under the 2017 rules and not under the fixed rules.
* `issue_41622_race`: running the two closures (`g.set(g.get() + 1)` each)
  under some schedule produces a data race in the Rustonomicon's sense: two
  threads access the same location, at least one access is a write, and
  nothing synchronises them. The race is observable as a lost update: two
  increments leave the value at 1.
-/

namespace RustSafety.DataRace2017

inductive Ty where
  | int
  | cell (t : Ty)
  | mutex (t : Ty)
  | guard (t : Ty)
  | ref (t : Ty)
  deriving DecidableEq, Repr

inductive Rules where
  /-- The standard library as shipped before the fix (Rust 1.18 and earlier). -/
  | y2017
  /-- After rust-lang/rust#41624 (Rust 1.19). -/
  | fixed
  deriving DecidableEq, Repr

mutual
  def send (r : Rules) : Ty → Bool
    | .int     => true
    | .cell t  => send r t
    | .mutex t => send r t
    | .guard _ => false             -- `MutexGuard` is never `Send`
    | .ref t   => sync r t          -- `&T: Send` iff `T: Sync`

  def sync (r : Rules) : Ty → Bool
    | .int     => true
    | .cell _  => false             -- `Cell` is never `Sync`
    | .mutex t => send r t          -- `Mutex<T>: Sync` iff `T: Send`
    | .guard t =>
      match r with
      | .y2017 => send r t          -- the bug: required only `T: Send`
      | .fixed => sync r t          -- the fix: requires `T: Sync`
    | .ref t   => sync r t
end

/-- Through a shared `&T`, can a thread mutate memory without
synchronising? -/
def sharedMut : Ty → Bool
  | .int     => false
  | .cell _  => true                -- `Cell::set` through `&Cell`
  | .mutex _ => false               -- access requires the lock
  | .guard t => sharedMut t         -- deref gives `&T` without re-locking
  | .ref t   => sharedMut t

/-- What `Sync` must guarantee: sharing `&T` across threads allows no
unsynchronised mutation. -/
def SyncSound (r : Rules) : Prop := ∀ t, sync r t = true → sharedMut t = false

/-- The type from the issue. -/
def guardCell : Ty := .guard (.cell .int)

/-- **The 2017 rules are unsound.** `MutexGuard<Cell<i32>>` is `Sync` yet
allows unsynchronised mutation through a shared reference. -/
theorem rules2017_unsound : ¬ SyncSound .y2017 := by
  intro h
  have := h guardCell (by decide)
  revert this; decide

/-- **The fixed rules are sound**, for every type. -/
theorem fixed_sound : SyncSound .fixed := by
  intro t
  induction t with
  | int => intro; rfl
  | cell t _ => intro h; simp [sync] at h
  | mutex t _ => intro; rfl
  | guard t ih => intro h; simp only [sync] at h; simpa [sharedMut] using ih h
  | ref t ih => intro h; simp only [sync] at h; simpa [sharedMut] using ih h

/-! ## The issue's program -/

/-- `rayon::join(a, b)` requires each closure to be `Send`. The closures
capture `&g` where `g : MutexGuard<Cell<i32>>`. -/
def joinTypechecks (r : Rules) : Bool := send r (.ref guardCell)

theorem issue_41622_typechecks : joinTypechecks .y2017 = true := by decide

theorem issue_41622_rejected_after_fix : joinTypechecks .fixed = false := by decide

/-- Memory accesses in an execution. -/
inductive Ev where
  | rd (t : Fin 2) (v : Nat)
  | wr (t : Fin 2) (v : Nat)
  deriving DecidableEq, Repr

def Ev.thread : Ev → Fin 2
  | .rd t _ => t
  | .wr t _ => t

def Ev.isWrite : Ev → Bool
  | .wr _ _ => true
  | .rd _ _ => false

/-- Two threads each run `g.set(g.get() + 1)` on the shared `Cell` (one
location). Each thread reads into a local register, then writes. -/
structure St where
  val   : Nat
  pc    : Fin 2 → Nat
  reg   : Fin 2 → Nat
  trace : List Ev

def step (s : St) (t : Fin 2) : St :=
  match s.pc t with
  | 0 => { s with reg := fun u => if u = t then s.val else s.reg u,
                  pc := fun u => if u = t then 1 else s.pc u,
                  trace := s.trace ++ [.rd t s.val] }
  | 1 => { s with val := s.reg t + 1,
                  pc := fun u => if u = t then 2 else s.pc u,
                  trace := s.trace ++ [.wr t (s.reg t + 1)] }
  | _ => s

def run (s : St) : List (Fin 2) → St
  | []      => s
  | t :: ts => run (step s t) ts

def start : St := { val := 0, pc := fun _ => 0, reg := fun _ => 0, trace := [] }

/-- The Rustonomicon's data race: two accesses to one location by different
threads, at least one a write, with no synchronisation between them. The
closures contain no synchronisation operation (both use the one guard that is
already held, and `Cell` access is plain memory access), so any such pair is
unsynchronised. -/
def racy (tr : List Ev) : Bool :=
  tr.any fun e₁ => tr.any fun e₂ => e₁.thread ≠ e₂.thread && (e₁.isWrite || e₂.isWrite)

/-- **The race.** Under the schedule "thread 0 reads, thread 1 reads, thread 0
writes, thread 1 writes", the accesses race, and the effect is a lost update:
two increments leave the value at 1. -/
theorem issue_41622_race :
    racy (run start [0, 1, 0, 1]).trace = true ∧ (run start [0, 1, 0, 1]).val = 1 := by
  decide

end RustSafety.DataRace2017
