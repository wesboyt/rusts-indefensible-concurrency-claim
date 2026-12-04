import Mathlib.Computability.Halting

/-!
# Theorem 0: memory safety is undecidable, so every sound checker is incomplete

This file is the link to Gödel. Gödel's first incompleteness theorem, Turing's
halting problem and Rice's theorem belong to one family of results, all proved
by diagonalisation. Gödel's first theorem follows from the undecidability of
halting (Kleene): a complete, effectively axiomatised theory of arithmetic
would decide halting.

Here we put use-after-free freedom in that family.

## Language

`Cmd` is a tiny imperative language over a heap of cells. It has `alloc`,
`free`, `use` and sequencing, plus `compute c n`, which runs an arbitrary
partial recursive function (Mathlib's `Nat.Partrec.Code`) and may diverge.
`Exec` is its big-step semantics. A program is **unsafe** if it can reach a
memory error: using or freeing a cell that is not allocated.

## Results

* `unsafe_iff_halts`: the program "allocate `x`; run `c` on `0`; free `x`;
  use `x`" is unsafe exactly when `c` halts on `0`.
* `safety_undecidable` (**Theorem 0**): no computable procedure decides the
  safety of these programs. The proof reduces from the halting problem.
* `sound_checker_incomplete`: every computable checker that is sound (it
  accepts only safe programs) rejects some safe program.

Rust's borrow checker is a decidable, sound static checker, so it must reject
some memory-safe programs. That much is forced by this undecidability result.
Theorem 2 (`Reclaim.lean`) then identifies a natural family it rejects: safe
lock-free memory reclamation, which needs information about other threads at
runtime.

Note on scope: decidability is stated over the computable index `c`. A decider
for all of `Cmd` would, composed with the computable map `c ↦ prog c`, decide
this family. We don't build a `Primcodable Cmd` instance to state it over all
of `Cmd`.
-/

namespace RustSafety.Undecidable

open Nat.Partrec

/-- Commands: heap operations, sequencing, and arbitrary (possibly
non-terminating) computation. -/
inductive Cmd where
  | alloc (x : ℕ)
  | free (x : ℕ)
  | use (x : ℕ)
  | seq (a b : Cmd)
  | compute (c : Code) (n : ℕ)

/-- Which cells are allocated. -/
abbrev Heap := ℕ → Bool

inductive Outcome where
  | ok (h : Heap)
  /-- A memory error: a use or free of an unallocated cell. -/
  | err

def setH (h : Heap) (x : ℕ) (b : Bool) : Heap := fun y => if y = x then b else h y

/-- Big-step semantics. A diverging `compute` has no outcome. -/
inductive Exec : Cmd → Heap → Outcome → Prop where
  | alloc (x h) : Exec (.alloc x) h (.ok (setH h x true))
  | free_ok (x h) : h x = true → Exec (.free x) h (.ok (setH h x false))
  | free_err (x h) : h x = false → Exec (.free x) h .err
  | use_ok (x h) : h x = true → Exec (.use x) h (.ok h)
  | use_err (x h) : h x = false → Exec (.use x) h .err
  | seq_ok (a b h h' o) : Exec a h (.ok h') → Exec b h' o → Exec (.seq a b) h o
  | seq_err (a b h) : Exec a h .err → Exec (.seq a b) h .err
  | compute (c n h) : (Code.eval c n).Dom → Exec (.compute c n) h (.ok h)

def empty : Heap := fun _ => false

/-- A program is unsafe if, from the empty heap, it can reach a memory
error. -/
def Unsafe (p : Cmd) : Prop := Exec p empty .err

def Safe (p : Cmd) : Prop := ¬ Unsafe p

/-- Allocate `0`; run `c` on input `0`; free `0`; use `0`. The last step is a
use-after-free, reached only if `c` halts. -/
def prog (c : Code) : Cmd :=
  .seq (.alloc 0) (.seq (.compute c 0) (.seq (.free 0) (.use 0)))

theorem unsafe_iff_halts (c : Code) : Unsafe (prog c) ↔ (Code.eval c 0).Dom := by
  constructor
  · intro h
    -- invert the derivation
    cases h with
    | seq_err _ _ _ ha => cases ha
    | seq_ok _ _ _ h₁ _ ha hrest =>
      cases ha
      cases hrest with
      | seq_err _ _ _ hc => cases hc
      | seq_ok _ _ _ h₂ _ hc _ =>
        cases hc with
        | compute _ _ _ hdom => exact hdom
  · intro hdom
    unfold Unsafe prog
    have h1 : setH empty 0 true 0 = true := by simp [setH]
    have h2 : setH (setH empty 0 true) 0 false 0 = false := by simp [setH]
    exact .seq_ok _ _ _ _ _ (.alloc 0 empty)
      (.seq_ok _ _ _ _ _ (.compute c 0 _ hdom)
        (.seq_ok _ _ _ _ _ (.free_ok 0 _ h1) (.use_err 0 _ h2)))

/-- **Theorem 0.** The safety of programs in this language is undecidable: no
computable predicate decides `Safe (prog c)`. -/
theorem safety_undecidable : ¬ ComputablePred (fun c : Code => Safe (prog c)) := by
  intro h
  have h' : ComputablePred (fun c : Code => (Code.eval c 0).Dom) := by
    have := h.not
    simp only [Safe, unsafe_iff_halts, not_not] at this
    exact this
  exact ComputablePred.halting_problem 0 h'

/-- A checker that is computable on this family and sound (it accepts only
safe programs) must reject some safe program. -/
theorem sound_checker_incomplete (check : Cmd → Bool)
    (hcomp : ComputablePred (fun c : Code => check (prog c) = true))
    (sound : ∀ p, check p = true → Safe p) :
    ∃ c, Safe (prog c) ∧ check (prog c) = false := by
  by_contra hne
  push Not at hne
  apply safety_undecidable
  have e : (fun c : Code => Safe (prog c)) = (fun c => check (prog c) = true) := by
    funext c
    apply propext
    constructor
    · intro hs
      cases hc : check (prog c)
      · exact absurd hc (hne c hs)
      · rfl
    · exact sound _
  rw [e]
  exact hcomp

end RustSafety.Undecidable
