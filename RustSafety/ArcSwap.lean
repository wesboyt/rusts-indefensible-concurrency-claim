import RustSafety.Protocol

/-!
# Why Rust's standard library has no atomic `Arc`

A shared, atomically replaceable `Arc<T>` (an `AtomicArc`) looks easy:

* **load** (reader): read the pointer from the shared cell, then increment
  the reference count stored inside the allocation it points to;
* **store** (writer): swap a new pointer into the cell, then drop the old
  `Arc`: decrement its count, and free the allocation if the count reaches
  zero.

The reader's window between reading the pointer and touching the allocation
is **silent**: it writes nothing to shared memory. So by Theorem 2′
(`Protocol.silent_window_unsafe`) the writer can't know the reader is there,
and some schedule frees the allocation first. This is the race that keeps an
atomic `Arc` out of `std`. The `arc-swap` crate avoids it by having the reader
first *write* a "debt" entry that writers scan, a mechanism in the style of
hazard pointers. That is exactly the write Theorem 2′ says cannot be avoided.

## Results

* `naive_load_window_silent`: the reader's pointer read is a silent step, and
  its next action dereferences the old allocation.
* `writer_frees_alone`: running alone, the writer frees the old allocation.
* `naive_atomic_arc_uaf`: so the naive protocol has a use-after-free, derived
  from Theorem 2′ rather than by searching for a schedule.
-/

namespace RustSafety.ArcSwap

open RustSafety.Protocol

/-- Thread-local state: a program counter and one register. -/
abbrev L := Nat × Nat

/-- Address `0` is the shared cell holding the current object's id. Address
`10 + x` is the reference count inside object `x`. -/
def cell : Nat := 0
def rc (x : Nat) : Nat := 10 + x

/-- Thread 0 loads (reader); thread 1 stores object `2` (writer). -/
def naive : Protocol 2 L where
  act i l :=
    if i = 0 then
      match l with
      | (0, _) => .read cell (fun v => (1, v))      -- read the pointer
      | (1, v) => .deref v (2, v)                    -- touch the allocation to bump its count
      | l      => .skip l
    else
      match l with
      | (0, _) => .write cell 2 (1, 0)               -- swap in the new object
      | (1, _) => .read (rc 1) (fun c => (2, c))     -- drop the old one: read its count
      | (2, c) => .write (rc 1) (c - 1) (3, c - 1)   -- decrement
      | (3, c) => if c = 0 then .free 1 (4, 0) else .skip (4, 0)
      | l      => .skip l

/-- The cell holds object `1`, whose only reference is the cell's. -/
def init : State 2 L where
  mem   := fun a => if a = cell then 1 else if a = rc 1 then 1 else 0
  freed := fun _ => false
  loc   := fun _ => (0, 0)
  uaf   := false

theorem naive_load_window_silent :
    Silent naive (run naive init (List.replicate 0 0)) 0 ∧
      naive.act 0 ((run naive init (List.replicate 1 0)).loc 0) = .deref 1 (2, 1) :=
  ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem writer_frees_alone : (run naive init [1, 1, 1, 1]).freed 1 = true := by
  decide

/-- **The naive atomic `Arc` has a use-after-free**, by Theorem 2′: the
reader reads the pointer, the writer swaps and drops the old object, and the
reader then touches freed memory. -/
theorem naive_atomic_arc_uaf : (run naive init ([0] ++ [1, 1, 1, 1] ++ [0])).uaf = true := by
  have h := silent_window_unsafe naive init 0 1 1 (2, 1)
    (by intro m hm; have : m = 0 := by omega
        subst this; exact naive_load_window_silent.1)
    naive_load_window_silent.2 [1, 1, 1, 1] (by decide) writer_frees_alone
  simpa using h

end RustSafety.ArcSwap
