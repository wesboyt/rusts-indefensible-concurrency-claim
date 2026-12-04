# rust_safety

Lean 4 formalization that tests Rust's 2017 claim of safe concurrency without
garbage collection against lock-free data structures.

## The claim

*The Rust Programming Language*, 1st edition, Introduction (2017 snapshot in
[sources/2017/book-1st-ed-introduction.txt](sources/2017/book-1st-ed-introduction.txt)):
Rust pursues safety, speed and concurrency "without having a garbage
collector", using compile-time checks with no runtime overhead, "while
eliminating all data races". The 2017 FAQ
([sources/2017/rust-lang-faq.txt](sources/2017/rust-lang-faq.txt)) adds that
ownership and borrowing guarantee memory safety without GC. The first edition
is no longer distributed and the FAQ URL now returns 404. Current wording is in
[sources/current/](sources/current/).

## Main result: the 2017 claims are false

[RustSafety/Claims2017.lean](RustSafety/Claims2017.lean) states the 2017
claims as Lean propositions and proves them false:

```lean
theorem claims2017_false :
    ¬ ClaimB' ∧ (∀ n M, 2 ≤ n → 0 < M → ¬ ClaimB n M) ∧ ¬ ClaimC
```

- **Claim B′ (primary)**: the same claim, read over *every* concurrent
  protocol, with any shared-memory layout, any metadata and any thread allowed
  to free. Read as: readers access shared memory without writing anything
  (zero runtime overhead), other threads reclaim memory without waiting for
  them (no collector holding it back), and nothing is ever used after being
  freed. False (Theorem 2′). This reading fixes no code and no notion of
  "policy", so the objection that Theorem 2's definition of "oblivious"
  depends on how state is split doesn't apply.
- **Claim B**: concurrency "without having a garbage collector", using
  "compile-time safety checks that produce no runtime overhead". Read as:
  lock-free shared memory can be reclaimed by ownership, meaning free
  decisions that never consult other threads at runtime, safely and without
  leaking. False for every `n ≥ 2` threads and every stack size (Theorem 2).
- **Claim C**: memory safety guaranteed by compile-time "ownership and
  borrowing" checks. Read as: a compile-time check can accept every
  memory-safe program. False, because memory safety is undecidable
  (Theorem 0).

**The refutation is structural.** Both results hold for *any* implementation
of the approach, including a perfect, bug-free compiler. They follow from what
compile-time ownership checking can and cannot know. Theorem 0 says any such
checker must reject some safe programs. Theorem 2 says safe lock-free
reclamation is among them: it needs a runtime mechanism that consults other
threads, which is the job of a garbage collector. What the Rust ecosystem
actually adopted, epoch reclamation, is exactly that kind of mechanism, and it
leaks without bound when a thread stalls (`claimB_real_solution`).

The file states each reading in its docstrings, including where a reading goes
beyond the literal words (Claim C). A 2017 standard-library bug
(rust-lang/rust#41622, `DataRace2017.lean`) is recorded as a supplement only.
It is not part of the argument.

## The argument

Rust's type checker is a formal proof system and is necessarily incomplete:
some safe programs can't be proved safe by it. Lock-free memory reclamation is
one of them. The safe moment to free a node depends on other threads' runtime
state, so no compile-time ownership discipline can decide it. Safety then comes
from `unsafe` code plus a runtime reclamation mechanism (epochs, hazard
pointers, reference counts), which is a garbage collection mechanism in all but
name. Turon's 2015 post introducing crossbeam's epochs calls part of it "GC"
([sources/2017/turon-2015-lock-freedom-without-gc.txt](sources/2017/turon-2015-lock-freedom-without-gc.txt)).

**The link to Gödel is proved, not assumed (Theorem 0).** Use-after-free
freedom is undecidable: the program "allocate `x`; run `c`; free `x`; use `x`"
is unsafe exactly when `c` halts. This puts memory safety in the same family of
diagonal undecidability results as Gödel's first incompleteness theorem, which
itself follows from the undecidability of halting. The consequence: every
computable, sound checker, the borrow checker included, rejects some
memory-safe programs.

Theorem 0 says *some* safe programs must be rejected. Theorems 1 to 3 say
*which*: safe lock-free reclamation, because the safe moment to free depends
on other threads' runtime state.

One distinction matters here. Theorem 0 is an undecidability result in the
Gödel/Turing family. Theorems 1 to 3 are not: for a fixed number of threads
and nodes their models are finite-state, and some of the proofs simply
evaluate concrete runs. Theorem 2 is an indistinguishability argument, the
kind used in the FLP impossibility result for distributed consensus.

## Results

| # | Statement | Status |
|---|---|---|
| 0 | **Memory safety is undecidable (Gödel/Turing family).** Over *all* programs of a Turing-complete language (instructions `alloc`, `free`, `use` and arbitrary partial recursive computation, with programs encoded through Mathlib's `Primcodable`), `Safe` is not a computable predicate. The proof reduces from the halting problem. So every computable checker that accepts only safe programs rejects some safe program. | Proved: `safety_undecidable : ¬ComputablePred Safe`, `sound_checker_incomplete` in [RustSafety/Undecidable.lean](RustSafety/Undecidable.lean) |
| 1 | **No static free point.** For any policy in which the popping thread frees the node it unlinked after a number of its own steps that it fixes itself, a Treiber stack admits a use-after-free. | Proved: `static_free_uaf` in [RustSafety/Treiber.lean](RustSafety/Treiber.lean) |
| 1a | The policy really does reclaim memory when the thread runs alone, so the bug isn't caused by a policy that never frees. | Proved: `static_free_reclaims` |
| 2 | **Every safe, live policy is a runtime collector.** For any number of threads `n ≥ 2`, any non-empty stack and any two distinct threads, a policy that never looks at other threads' state and that frees node 0 when the remover runs alone admits a use-after-free. Threads loop forever and keep their own retired lists, so batching, delays and quarantines are covered. | Proved: `oblivious_unsafe` in [RustSafety/Reclaim.lean](RustSafety/Reclaim.lean) |
| 2′ | **Readers must write, for every protocol.** Any shared memory, any metadata, any thread may free. If a reader reaches a dereference of node `t` through steps that change no shared state, and the other threads can free `t` without it, some schedule dereferences freed memory. So in every safe protocol, either reclamation waits for readers or readers write to shared memory first. | Proved: `silent_window_unsafe`, `safe_blocks_on_silent_reader`, `readers_must_write` in [RustSafety/Protocol.lean](RustSafety/Protocol.lean) |
| 2a | **Why `std` has no atomic `Arc`.** A naive atomically replaceable `Arc` (read the pointer, then bump the count inside the allocation) has a silent window, so it has a use-after-free, derived from Theorem 2′. `arc-swap` fixes it by having readers write a debt entry first: the write Theorem 2′ says is unavoidable. | Proved: `naive_atomic_arc_uaf` in [RustSafety/ArcSwap.lean](RustSafety/ArcSwap.lean) |
| 2i | Instances: freeing at once (Theorem 1's static free point, `eager_unsafe`) and freeing in batches of 2 (`batch_unsafe`). | Proved |
| 2s | Safe runtime collectors exist. A policy that frees a node only when no thread is about to dereference it is safe for every `n`, every stack size and every schedule. The "scan other threads" policy is such a policy and does reclaim, so it cannot be oblivious. | Proved: `respects_safe`, `scan_safe`, `scan_reclaims`, `scan_not_oblivious` |
| 2n | The liveness hypothesis is necessary. Never freeing is oblivious and safe, but it leaks every node. | Proved: `never_oblivious`, `never_safe`, `never_free_leaks` |
| 3a | **A stalled thread blocks reclamation.** In every reachable state where thread `k` is pinned at local epoch `L`, if `k` never runs again, then whatever the other threads do, the epoch stays at most `L+1` and no node retired at epoch `L` or later is ever freed. | Proved: `stall_no_reclaim`, `reachable_stall_no_reclaim` in [RustSafety/Epoch.lean](RustSafety/Epoch.lean) |
| 3p | **Epochs in the real `pop`: safe, yet leaking.** With real dereferences, epoch reclamation never causes a use-after-free (every `n`, stack size and schedule). If a reader stalls holding node 0, another thread really pops `N` nodes and all `N` stay unfreed. When the stalled reader resumes, its dereference is safe, which is exactly why nothing could be freed. | Proved: `ep_safe`, `ep_stall_leak`, `ep_stall_then_resume_safe` in [RustSafety/EpochPop.lean](RustSafety/EpochPop.lean) |
| 3h | **Hazard pointers in the real `pop`: safe and bounded.** With protect, validate and dereference as separate steps: no use-after-free (every `n`, stack size and schedule), and after any collect at most `n` retired nodes remain unfreed, however many threads have stalled. | Proved: `hp_safe`, `hp_bound`, `hp_reclaims` in [RustSafety/HazardPop.lean](RustSafety/HazardPop.lean) |
| 3v | **Validation is essential.** Without the re-check of `top` after publishing the hazard, a concrete schedule causes a use-after-free. With it, the same schedule is safe. | Proved: `no_validation_uaf`, `validation_saves` |
| — | Abstract versions of 3 and 3h (no dereferences), kept for reference. | `Epoch.lean` (`epoch_stall_unbounded`), `Hazard.lean` (`collect_bound`, `hazard_stall_bounded`) |

With a reader stalled for 1,000 pops, epochs leave 1,000 nodes unfreed.
Hazard pointers leave at most one per thread. Both schemes are safe only
because they inspect every other thread's state at runtime.

### Definition used by Theorem 2

A reclamation policy decides, for a thread and a node on that thread's
retired list, whether to free the node now. The decision may read the whole
machine state.

- The policy is **oblivious** if, for thread `i`, it decides the same way in
  any two states that agree on the shared stack, the error flag and thread
  `i`'s own state (its `pc`, retired list and pop count). In other words, it
  never depends on other threads.
- Any policy that isn't oblivious is a **runtime collector**: deciding to free
  requires inspecting other threads' state at runtime.

Epoch pins and hazard slots are exactly that kind of state. Scanning thread
states for references is the root scan of a tracing collector. In the model, a
thread's `pc` stands for all of its state, including anything it publishes for
other threads to read.

No proof contains `sorry`. All proofs use only Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`).

## Scope and limits

* **Sequential consistency.** Every model assumes sequentially consistent
  memory. The impossibility results (1, 2, 3a, 3p's leak, 3v) survive weaker
  memory models, because those only add executions. The safety results (2s,
  3p's safety, 3h) rely on it: real hazard pointers and epochs need SeqCst
  fences.
* **No `push`, no node reuse.** So there is no ABA. Adding these can only add
  schedules, so the counterexamples stand. The safety results would need a
  stronger side condition that also protects nodes awaiting a CAS.
* **`n ≥ 2`.** With a single thread, no other thread can hold a reference, so
  Theorem 2 requires two distinct threads.
* **Theorem 2's definition.** The result depends on the definition of "runtime
  collector" above. A critic who reserves "garbage collection" for tracing
  collectors built into a language runtime can reject the label. The
  mathematics doesn't change: no safe, live policy decides without inspecting
  other threads' state.
* **Epoch model.** It follows Turon's 2015 post, with an unbounded epoch
  counter instead of one modulo 3, which is equivalent up to relabelling.
  Current crossbeam-epoch differs in detail; the 2015 post is the claim under
  test.
* **Hazard bound.** The bound of `n` comes from collecting after every pop with
  one global retired list. Real hazard pointers scan every R retirements with
  per-thread lists, so their bound is larger, but still independent of how
  long a thread stalls.
* **Abstract models.** In `Epoch.lean` and `Hazard.lean`, "completes N
  operations" holds by construction. The `pop` models (`EpochPop.lean`,
  `HazardPop.lean`) count only successful CASes.
* **Scope.** This is a result about one class of algorithms, lock-free
  reclamation. It is not an impossibility result for all of Rust: a
  `Mutex`-protected stack with a fixed free point is safe.

## Open items from review

* Model a bounded, tagged array-pool stack written in safe Rust, and restate
  liveness as returning memory to the allocator.
* Add a `Mutex` control, where a fixed free point is safe.
* Add `push`, node reuse and ABA.
* Michael–Scott queue; Harris's list under hazard pointers.
* A weak-memory (store-buffering) counterexample for hazard pointers without a
  fence.
* Leaks are safe in Rust (RFC 1066), so the "without GC" claim has to be read
  as including memory actually being reclaimed.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned
in `lean-toolchain`. Theorem 0 depends on Mathlib (`v4.36.0`). Fetch its
prebuilt files once, then build:

```
lake exe cache get
lake build
```
