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

## The argument

Rust's type checker is a formal proof system and is necessarily incomplete:
some safe programs can't be proved safe by it. Lock-free memory reclamation is
one of them. The safe moment to free a node depends on other threads' runtime
state, so no compile-time ownership discipline can decide it. Safety then comes
from `unsafe` code plus a runtime reclamation mechanism (epochs, hazard
pointers, reference counts), which is a garbage collection mechanism in all but
name. Turon's 2015 post introducing crossbeam's epochs calls part of it "GC"
([sources/2017/turon-2015-lock-freedom-without-gc.txt](sources/2017/turon-2015-lock-freedom-without-gc.txt)).

Gödel explains why an incomplete checker is expected. The proofs here are
concrete constructions over an adversarial scheduler, not an appeal to Gödel.

## Results

| # | Statement | Status |
|---|---|---|
| 1 | **No static free point.** For any policy in which the popping thread frees the node it unlinked after a number of its own steps that it fixes itself, a Treiber stack admits a use-after-free. | Proved: `static_free_uaf` in [RustSafety/Treiber.lean](RustSafety/Treiber.lean) |
| 1a | The policy really does reclaim memory when the thread runs alone, so the bug isn't caused by a policy that never frees. | Proved: `static_free_reclaims` |
| 2 | **Every safe, live policy is a runtime collector.** If a policy never looks at other threads' state and frees memory when the remover runs alone, some schedule causes a use-after-free. Theorem 1 is the special case of fixed delays. | Proved: `oblivious_unsafe` in [RustSafety/Reclaim.lean](RustSafety/Reclaim.lean) |
| 2s | Safe runtime collectors exist. A policy that frees a node only when no thread is about to dereference it is safe for any number of threads, any stack size and every schedule. The "scan other threads" policy meets that condition and does reclaim, so it cannot be oblivious. | Proved: `respects_safe`, `scan_safe`, `scan_reclaims`, `scan_not_oblivious` |
| 2n | The liveness hypothesis is necessary. Never freeing is oblivious and safe, but it leaks every node. | Proved: `never_oblivious`, `never_safe`, `never_free_leaks` |
| 3a | **A stalled thread blocks reclamation.** If one thread is pinned at epoch `L` and never runs again, then whatever the other threads do, the epoch stays at most `L+1`, and no node retired at epoch `L` or later is ever freed. | Proved: `stall_no_reclaim` in [RustSafety/Epoch.lean](RustSafety/Epoch.lean) |
| 3b | **Lock-free, yet unbounded garbage.** With thread 0 stalled, thread 1 completes any number `N` of operations, and at least `N` nodes stay unfreed. | Proved: `epoch_stall_unbounded` |
| 3s | Sanity check: without a stall, the same scheme does free memory. | Proved: `no_stall_reclaims` |
| 3c | **Control: hazard pointers stay bounded.** Right after any collect, at most `n` retired nodes remain (`n` = number of threads), under every schedule, stalls included. A collect never frees a node a hazard slot names. | Proved: `collect_bound`, `collect_keeps_protected` in [RustSafety/Hazard.lean](RustSafety/Hazard.lean) |
| 3c′ | The 3b scenario under hazard pointers: thread 0 stalls while protecting a node, thread 1 completes `N` operations, and at most 2 nodes are left unfreed for every `N`. | Proved: `hazard_stall_bounded` |

With thread 0 stalled for 1,000 operations, epochs leave 1,000 nodes unfreed.
Hazard pointers leave 1: the node the stalled thread is protecting. Both
schemes work only by inspecting every other thread's state at runtime.

### Definition used by Theorem 2

A reclamation policy decides, after a thread has unlinked a node, whether that
thread frees it now. The decision may read the whole machine state.

- The policy is **oblivious** if, for thread `i`, it decides the same way in
  any two states that agree on the shared stack, the error flag and thread
  `i`'s own state. In other words, it never depends on other threads.
- Any policy that isn't oblivious is a **runtime collector**: deciding to free
  requires inspecting other threads' state at runtime.

Epoch pins and hazard slots are exactly that kind of state. Scanning thread
states for references is the root scan of a tracing collector. In the model, a
thread's `pc` stands for all of its state, including anything it publishes for
other threads to read.

No proof contains `sorry`. Theorems 1, 2 and 3 use only `propext` and
`Quot.sound`. Theorem 3c also uses `Classical.choice`, through a core-library
list lemma. All three are Lean's standard axioms.

## Scope and limits

* Theorem 1 models the textbook Treiber `pop` with two threads and a two-node
  stack. One counterexample is enough for Theorem 1.
* Theorem 3 models epoch reclamation as Turon's 2015 post describes it, with
  an unbounded epoch counter instead of one modulo 3, which is equivalent up
  to relabelling. Current crossbeam-epoch differs in detail; the 2015 post is
  the claim under test.
* Theorem 2 depends on its definition of "runtime collector", stated above.
  Someone who reserves "garbage collection" for tracing collectors built into
  a language runtime can reject the label. The mathematics doesn't change: no
  safe, live policy decides without inspecting other threads' state.
* Theorem 2's counterexample uses two threads and a two-node stack, which is
  enough to refute a universal claim. Its safety half (`respects_safe`) holds
  for any number of threads and any stack size.
* This is a result about one class of algorithms, lock-free reclamation. It is
  not an impossibility result for all of Rust.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned
in `lean-toolchain`.

```
lake build
```
