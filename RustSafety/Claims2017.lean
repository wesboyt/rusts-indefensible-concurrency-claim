import RustSafety.Undecidable
import RustSafety.Reclaim
import RustSafety.DataRace2017
import RustSafety.EpochPop
import RustSafety.Protocol
import RustSafety.ArcSwap

/-!
# Rust's 2017 claims, stated as propositions and refuted

The 2017 claims (verbatim copies are in `sources/2017/`):

* *The Rust Programming Language*, 1st edition, Introduction: Rust is focused
  on "safety, speed, and concurrency". It "maintains these goals without
  having a garbage collector", improving on other languages "by having a number
  of compile-time safety checks that produce no runtime overhead, while
  eliminating all data races".
* rust-lang.org FAQ (2017): Rust guarantees "memory safety (no segfaults)
  without requiring garbage collection", avoiding the need for GC "through its
  system of ownership and borrowing", a system that also helps with
  concurrency.

A natural-language claim can't be refuted formally until it is stated
formally. Each section below gives one **reading** of a claim as a Lean
proposition, says why the reading is fair, and proves the proposition false.

**The refutation is structural, not a bug report.** Claims B and C are false
for *every* implementation of the approach, including a perfect,
bug-free compiler and standard library. They fail because of what compile-time
ownership checking can and cannot know, not because of a mistake in some
version of Rust:

| Claim | Reading | Refuted by |
|---|---|---|
| B′ (primary). "without having a garbage collector", "compile-time safety checks that produce no runtime overhead" | for *any* protocol: readers access shared memory without writing anything (zero runtime overhead), while other threads reclaim memory without waiting for them (no collector holding it back), and nothing is ever used after being freed | `claimB'_false`, from Theorem 2′: **no** protocol does this |
| B. "without having a garbage collector", "compile-time safety checks that produce no runtime overhead" | lock-free shared memory can be reclaimed by ownership: free decisions that never consult other threads at runtime | `claimB_false`, from Theorem 2: **no** such policy exists |
| C. memory safety via "ownership and borrowing" compile-time checks | a compile-time check can accept every memory-safe program | `claimC_false`, from Theorem 0: **no** computable checker does |

The two results fit together. Theorem 0 says any compile-time checker must
reject some safe programs. Theorem 2 says safe lock-free memory reclamation is
among them: whatever the checker, those programs need a runtime mechanism that
consults other threads. That is the job a garbage collector does.

`claimB_real_solution` records what the ecosystem actually used: epoch
reclamation, a runtime mechanism that consults every thread and leaks without
bound if one thread stalls.

A supplementary section at the end records a 2017 implementation bug
(rust-lang/rust#41622). It is **not** part of the argument: the structural
results above don't depend on it.
-/

namespace RustSafety.Claims2017

open RustSafety

/-! ## Claim B: concurrency "without having a garbage collector" -/

/-- **Reading B.** For lock-free shared memory (a Treiber stack with `n`
threads and `M` nodes), memory can be managed the way ownership manages it:
by a reclamation policy that is

* *oblivious*: each free is decided from the freeing thread's own state and
  the shared data, never by inspecting other threads at runtime. That is what
  "compile-time checks with no runtime overhead" and "without having a garbage
  collector" amount to;
* *safe*: no use-after-free under any schedule;
* *live*: it actually frees memory, rather than leaking it.

Rust's own definition of safety allows leaks (`mem::forget` is safe), so
liveness is the content of "without a garbage collector": memory is reclaimed,
just not by a collector. Without liveness, the claim would hold trivially by
never freeing anything (`Reclaim.never_safe`). -/
def ClaimB (n M : Nat) : Prop :=
  ∃ pol : Reclaim.Policy n, Reclaim.Oblivious pol ∧
    (∀ sched, (Reclaim.run M pol (Reclaim.init n) sched).uaf = false) ∧
    ∃ i, Reclaim.SoloReclaims M pol i

/-- **Claim B is false** for every number of threads `n ≥ 2` and every
non-empty stack. Every safe, live policy must consult other threads at runtime
(Theorem 2). -/
theorem claimB_false (n M : Nat) (hn : 2 ≤ n) (hM : 0 < M) : ¬ ClaimB n M := by
  rintro ⟨pol, ob, safe, i, live⟩
  -- pick a reader `j` distinct from the remover `i`
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : j ≠ i := by
    intro h
    by_cases h0 : i.val = 0
    · have : j.val = 1 := by simp [j, h0]
      omega
    · have : j.val = 0 := by simp [j, h0]
      exact h0 (by rw [← h]; exact this)
  obtain ⟨sched, hu⟩ := Reclaim.oblivious_unsafe M hM pol i j hij ob live
  rw [safe sched] at hu
  contradiction

/-- What the ecosystem actually used instead: epoch reclamation (crossbeam,
introduced in Turon's 2015 post "Lock-freedom without garbage collection"). It
is safe, but it is a runtime mechanism. It consults every thread's pin, and
if one thread stalls, garbage grows with the work done: every one of the `N`
nodes another thread pops stays unfreed. -/
theorem claimB_real_solution (N : Nat) :
    (∀ (M : Nat) (sched : List (Fin 2)), (EpochPop.run M (EpochPop.init 2) sched).uaf = false) ∧
      N ≤ (EpochPop.run (N + 1) (EpochPop.stalled (N + 1)) (EpochPop.ops N)).garbage.length :=
  ⟨fun M sched => EpochPop.ep_safe M sched, (EpochPop.ep_stall_leak N).2.1⟩

/-! ## Claim B′: the protocol-general reading -/

/-- **Reading B′ (primary).** Some concurrent protocol, with any shared memory
layout, any metadata and any thread allowed to free, achieves all three of:

* *zero runtime overhead for readers*: a reader reaches a node and
  dereferences it while writing nothing to shared memory, the way a
  compile-time borrow costs nothing at runtime;
* *no collector holding memory back*: the other threads can reclaim that node
  without waiting for the reader;
* *memory safety*: no schedule ever dereferences freed memory.

Reading B fixed the reader's code and let only the remover free, which left
room for objections about how state is split. B′ fixes nothing: it ranges
over every protocol. -/
def ClaimB' : Prop :=
  ∃ (n : Nat) (L : Type) (P : Protocol.Protocol n L) (s₀ : Protocol.State n L)
    (j : Fin n) (k t : Nat) (next : L) (τ : List (Fin n)),
    Protocol.SafeFrom P s₀ ∧
    (∀ m, m < k → Protocol.Silent P (Protocol.run P s₀ (List.replicate m j)) j) ∧
    P.act j ((Protocol.run P s₀ (List.replicate k j)).loc j) = .deref t next ∧
    (∀ x ∈ τ, x ≠ j) ∧ (Protocol.run P s₀ τ).freed t = true

/-- **Claim B′ is false.** No protocol has zero-overhead readers, reclamation
that doesn't wait for them, and memory safety (Theorem 2′). -/
theorem claimB'_false : ¬ ClaimB' := by
  rintro ⟨n, L, P, s₀, j, k, t, next, τ, hsafe, hsil, hderef, hτ, hfree⟩
  have := Protocol.silent_window_unsafe P s₀ j k t next hsil hderef τ hτ hfree
  rw [hsafe] at this
  contradiction

/-- The standard example: the naive atomic `Arc` has exactly this shape, and
it is unsafe. -/
theorem claimB'_example : (Protocol.run ArcSwap.naive ArcSwap.init
    ([0] ++ [1, 1, 1, 1] ++ [0])).uaf = true := ArcSwap.naive_atomic_arc_uaf

/-! ## Claim C: memory safety through compile-time checks -/

/-- **Reading C (interpretive).** Rust's compile-time checks keep "safety"
for the programs it is meant for: a computable compile-time check accepts
exactly the memory-safe programs. This reading goes beyond the words: the
Book never says the checks accept *every* safe program. But "maintains these
goals" through compile-time checks, without a runtime collector, needs the
checks to cover whatever safe programs the goals require. Theorem 0 shows no
checker covers them all. Theorem 2 shows a family it can't cover: safe
lock-free reclamation. -/
def ClaimC : Prop :=
  ∃ check : Undecidable.Prog → Bool, Computable check ∧
    ∀ p, check p = true ↔ Undecidable.Safe p

/-- **Claim C is false.** Memory safety is undecidable (Theorem 0), so no
computable check accepts exactly the safe programs. -/
theorem claimC_false : ¬ ClaimC := by
  rintro ⟨check, hcomp, hiff⟩
  obtain ⟨p, hs, hc⟩ := Undecidable.sound_checker_incomplete check hcomp (fun p h => (hiff p).1 h)
  rw [(hiff p).2 hs] at hc
  contradiction

/-! ## Summary -/

/-- **The 2017 claims are structurally false.** No concurrent protocol gives
zero-overhead readers, reclamation that doesn't wait for them, and memory
safety (Claim B′). Lock-free memory can't be reclaimed safely by ownership
alone (Claim B). No compile-time checker accepts every memory-safe program
(Claim C). None of these depends on any bug. -/
theorem claims2017_false :
    ¬ ClaimB' ∧ (∀ n M, 2 ≤ n → 0 < M → ¬ ClaimB n M) ∧ ¬ ClaimC :=
  ⟨claimB'_false, claimB_false, claimC_false⟩

/-! ## Supplementary: a 2017 implementation bug (not part of the argument)

The structural results above hold for any correct implementation. Separately,
Rust as actually shipped in 2017 also failed "eliminating all data races"
because of a bug in the standard library's trait rules. This is recorded for
completeness only. -/

/-- **Reading A (literal).** Every type that Rust 2017's auto-trait rules
mark `Sync` (safe to share between threads) is free of unsynchronised
mutation through a shared reference. This is exactly what "eliminating all
data races" requires of the type system, by the Rustonomicon's definition of
a data race. -/
def ClaimA : Prop := DataRace2017.SyncSound .y2017

/-- **Claim A is false for Rust as shipped in 2017.**
`MutexGuard<Cell<i32>>` was `Sync`, and a safe program raced on the `Cell`
(rust-lang/rust#41622, fixed in Rust 1.19). -/
theorem claimA_false : ¬ ClaimA := DataRace2017.rules2017_unsound

/-- The concrete witness: the issue's program typechecks under the 2017 rules,
it races (a lost update), and the fixed rules reject it. -/
theorem claimA_witness :
    DataRace2017.joinTypechecks .y2017 = true ∧
      DataRace2017.racy (DataRace2017.run DataRace2017.start [0, 1, 0, 1]).trace = true ∧
      DataRace2017.joinTypechecks .fixed = false :=
  ⟨DataRace2017.issue_41622_typechecks, DataRace2017.issue_41622_race.1,
    DataRace2017.issue_41622_rejected_after_fix⟩


end RustSafety.Claims2017
