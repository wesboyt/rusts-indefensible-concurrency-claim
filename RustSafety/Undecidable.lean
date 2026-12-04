import Mathlib.Computability.Halting

/-!
# Theorem 0: memory safety is undecidable, so every sound checker is incomplete

This file is the link to Gödel. Gödel's first incompleteness theorem, Turing's
halting problem and Rice's theorem belong to one family of results, all proved
by diagonalisation. Gödel's first theorem follows from the undecidability of
halting (Kleene): a complete, effectively axiomatised theory of arithmetic
would decide halting.

Here we put use-after-free freedom in that family, **over all programs** of a
small but Turing-complete language.

## Language

A program is a list of instructions: `alloc x`, `free x`, `use x`, and
`compute c n`, which runs an arbitrary partial recursive function (Mathlib's
`Nat.Partrec.Code`) and may diverge. A program is **unsafe** if, from the
empty heap, it can reach a memory error: using or freeing a cell that is not
allocated. Straight-line lists lose nothing: loops and arbitrary control flow
come from `compute`.

Programs are encoded as natural numbers through Mathlib's `Primcodable`
instances: an instruction is a sum of products, and a program is a list. So
"computable" below has its standard meaning on the set of *all* programs.

## Results

* `unsafe_iff_halts`: the program "allocate `0`; run `c` on `0`; free `0`;
  use `0`" is unsafe exactly when `c` halts on `0`.
* `safety_undecidable` (**Theorem 0**): `Safe` is not a computable predicate
  on programs. No algorithm decides memory safety.
* `sound_checker_incomplete`: every computable checker that is sound (it
  accepts only safe programs) rejects some safe program.

Rust's borrow checker is a decidable, sound static checker, so it must reject
some memory-safe programs. That much is forced by this undecidability result.
Theorems 1 to 3 then identify a natural family it rejects: safe lock-free
memory reclamation, which needs information about other threads at runtime.
-/

namespace RustSafety.Undecidable

open Nat.Partrec

/-- One instruction. -/
inductive Instr where
  | alloc (x : ℕ)
  | free (x : ℕ)
  | use (x : ℕ)
  /-- Run partial recursive function `c` on input `n`. Diverges if it does. -/
  | compute (c : Code) (n : ℕ)

/-- A program is a list of instructions. -/
abbrev Prog := List Instr

/-- Instructions as a sum of products, so they inherit Mathlib's encodings. -/
def Instr.equiv : Instr ≃ ℕ ⊕ ℕ ⊕ ℕ ⊕ (Code × ℕ) where
  toFun
    | .alloc x     => .inl x
    | .free x      => .inr (.inl x)
    | .use x       => .inr (.inr (.inl x))
    | .compute c n => .inr (.inr (.inr (c, n)))
  invFun
    | .inl x                  => .alloc x
    | .inr (.inl x)           => .free x
    | .inr (.inr (.inl x))    => .use x
    | .inr (.inr (.inr (c, n))) => .compute c n
  left_inv i := by cases i <;> rfl
  right_inv s := by rcases s with x | x | x | ⟨c, n⟩ <;> rfl

instance : Primcodable Instr := Primcodable.ofEquiv _ Instr.equiv

/-- Which cells are allocated. -/
abbrev Heap := ℕ → Bool

inductive Outcome where
  | ok (h : Heap)
  /-- A memory error: a use or free of an unallocated cell. -/
  | err

def setH (h : Heap) (x : ℕ) (b : Bool) : Heap := fun y => if y = x then b else h y

/-- Big-step semantics. A diverging `compute` has no outcome. -/
inductive Exec : Prog → Heap → Outcome → Prop where
  | nil (h) : Exec [] h (.ok h)
  | alloc (x rest h o) : Exec rest (setH h x true) o → Exec (.alloc x :: rest) h o
  | free_ok (x rest h o) : h x = true → Exec rest (setH h x false) o →
      Exec (.free x :: rest) h o
  | free_err (x rest h) : h x = false → Exec (.free x :: rest) h .err
  | use_ok (x rest h o) : h x = true → Exec rest h o → Exec (.use x :: rest) h o
  | use_err (x rest h) : h x = false → Exec (.use x :: rest) h .err
  | compute (c n rest h o) : (Code.eval c n).Dom → Exec rest h o →
      Exec (.compute c n :: rest) h o

def empty : Heap := fun _ => false

/-- A program is unsafe if, from the empty heap, it can reach a memory
error. -/
def Unsafe (p : Prog) : Prop := Exec p empty .err

def Safe (p : Prog) : Prop := ¬ Unsafe p

/-! ## The reduction from halting -/

/-- Allocate `0`; run `c` on input `0`; free `0`; use `0`. The last
instruction is a use-after-free, reached only if `c` halts. -/
def prog (c : Code) : Prog := [.alloc 0, .compute c 0, .free 0, .use 0]

theorem unsafe_iff_halts (c : Code) : Unsafe (prog c) ↔ (Code.eval c 0).Dom := by
  constructor
  · intro h
    cases h with
    | alloc _ _ _ _ h =>
      cases h with
      | compute _ _ _ _ _ hdom _ => exact hdom
  · intro hdom
    have h1 : setH empty 0 true 0 = true := by simp [setH]
    have h2 : setH (setH empty 0 true) 0 false 0 = false := by simp [setH]
    exact .alloc _ _ _ _ (.compute _ _ _ _ _ hdom (.free_ok _ _ _ _ h1 (.use_err _ _ _ h2)))

/-- Building `prog c` from `c` is primitive recursive. -/
theorem prog_primrec : Primrec prog := by
  have hc : Primrec (fun c : Code => Instr.compute c 0) := by
    have h : Primrec (fun c : Code => Instr.equiv.symm (.inr (.inr (.inr (c, 0))))) :=
      Primrec.of_equiv_symm.comp
        (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
          (Primrec.pair Primrec.id (Primrec.const 0)))))
    exact h.of_eq fun c => rfl
  have h : Primrec (fun c : Code =>
      Instr.alloc 0 :: Instr.compute c 0 :: [Instr.free 0, Instr.use 0]) :=
    Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp hc (Primrec.const _))
  exact h.of_eq fun c => rfl

/-- The family `prog c` alone is already undecidable. -/
theorem family_undecidable : ¬ ComputablePred (fun c : Code => Safe (prog c)) := by
  intro h
  have h' : ComputablePred (fun c : Code => (Code.eval c 0).Dom) := by
    have := h.not
    simp only [Safe, unsafe_iff_halts, not_not] at this
    exact this
  exact ComputablePred.halting_problem 0 h'

/-! ## Theorem 0, over all programs -/

/-- **Theorem 0.** Memory safety is undecidable: `Safe` is not a computable
predicate on programs. -/
theorem safety_undecidable : ¬ ComputablePred (Safe : Prog → Prop) := by
  intro h
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 h
  apply family_undecidable
  refine ComputablePred.computable_iff.2 ⟨f ∘ prog, hf.comp prog_primrec.to_comp, ?_⟩
  rw [hfe]
  rfl

/-- **Every computable sound checker is incomplete.** A computable checker
that accepts only safe programs rejects some safe program. -/
theorem sound_checker_incomplete (check : Prog → Bool) (hcomp : Computable check)
    (sound : ∀ p, check p = true → Safe p) :
    ∃ p, Safe p ∧ check p = false := by
  by_contra hne
  push Not at hne
  apply safety_undecidable
  refine ComputablePred.computable_iff.2 ⟨check, hcomp, ?_⟩
  funext p
  apply propext
  constructor
  · intro hs
    cases hc : check p
    · exact absurd hc (hne p hs)
    · rfl
  · exact sound p

end RustSafety.Undecidable
