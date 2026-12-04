# Rust's indefensible concurrency claim

In 2017, Rust promised safe concurrency **without a garbage collector**,
backed by **compile-time checks that cost nothing at runtime**. This
repository proves, in the Lean theorem prover, that no language can keep that
promise for lock-free shared memory. The reason isn't a bug in Rust. It's a
limit on what compile-time checking can know.

Every proof is machine-checked. Clone the repository, run `lake build`, and
Lean confirms each one.

## What Rust claimed

From *The Rust Programming Language*, 1st edition, Introduction (2017):

> Rust is a systems programming language focused on three goals: safety,
> speed, and concurrency. It maintains these goals without having a garbage
> collector, making it a useful language for a number of use cases other
> languages aren't good at […]. It improves on current languages targeting
> this space by having a number of compile-time safety checks that produce no
> runtime overhead, while eliminating all data races.

The 2017 rust-lang.org FAQ said Rust guarantees memory safety "without
requiring garbage collection", through ownership and borrowing.

Both pages have since been taken down: the first edition is no longer
distributed, and the FAQ URL returns 404. Archived copies are in
[sources/2017/](sources/2017/), and today's wording is in
[sources/current/](sources/current/).

## Why the claim can't hold

**1. Every compile-time checker rejects some safe programs.** No algorithm can
decide, for every program, whether it ever uses memory after freeing it. This
is the same kind of result as Turing's halting problem and Gödel's
incompleteness theorem. So a checker that only accepts safe programs, as Rust's
borrow checker aims to, must also reject some programs that are safe.

**2. Sharing memory between threads without locks is one of those programs.**
Picture two threads sharing a linked list. Thread A reads a pointer to a node
and is about to look inside it. Thread B removes that node from the list and
wants to free it. If B frees it now, A reads freed memory and the program is
broken. B can only know A is there if A *told* it, by writing something to
shared memory before looking: a reference count, a "hazard" flag, an epoch
marker. That write happens at runtime, every time. No compile-time check can
replace it, because whether A is there depends on how the threads happen to be
scheduled.

**3. Every working solution in Rust does that runtime work.** `Arc` increments
a count. The crossbeam crate's epochs make readers announce themselves.
Hazard pointers make readers publish what they're using. These are runtime
mechanisms that track which memory other threads might still use: the job of
a garbage collector. The epoch scheme the Rust ecosystem adopted for lock-free
code also stops freeing memory entirely if one thread stalls.

## The proof

[RustSafety/Claims2017.lean](RustSafety/Claims2017.lean) states the claim
three ways, from most to least literal, and proves all three false:

```lean
theorem claims2017_false :
    ¬ ClaimB' ∧ (∀ n M, 2 ≤ n → 0 < M → ¬ ClaimB n M) ∧ ¬ ClaimC
```

| Claim | In plain words | Why it's false |
|---|---|---|
| **B′** (main) | Some way of sharing memory between threads lets readers do no extra work at runtime, lets other threads free memory without waiting for them, and is still safe. | No such scheme exists, whatever data it shares and whichever thread frees (Theorem 2′). |
| **B** | Shared memory in a lock-free stack can be freed the way ownership frees it: each thread decides alone, without checking on other threads. | Every such rule eventually frees memory another thread is still reading (Theorem 2). |
| **C** | A compile-time check can accept every memory-safe program. | Memory safety is undecidable (Theorem 0). |

None of these depends on a bug. Each holds for any implementation, including
a perfect compiler.

## Theorem guide

| Theorem | Plain statement | File |
|---|---|---|
| 0 | No algorithm decides memory safety, so every safe-only checker rejects some safe programs. | [Undecidable.lean](RustSafety/Undecidable.lean) |
| 1 | In a lock-free stack, freeing a node at a fixed point in the remover's own code is unsafe. | [Treiber.lean](RustSafety/Treiber.lean) |
| 2 | Any freeing rule that never checks on other threads is unsafe, for any number of threads. Batching and delays don't help. | [Reclaim.lean](RustSafety/Reclaim.lean) |
| 2′ | For *any* scheme: if a reader writes nothing before looking at a node, other threads can't safely free it without waiting. Readers must write. | [Protocol.lean](RustSafety/Protocol.lean) |
| — | Why Rust's standard library has no atomic `Arc`: the obvious version is unsafe, by Theorem 2′. | [ArcSwap.lean](RustSafety/ArcSwap.lean) |
| 3 | Epoch reclamation is safe, but if one thread stalls, nothing is ever freed again. With a reader stalled for 1,000 operations, 1,000 nodes stay unfreed. | [EpochPop.lean](RustSafety/EpochPop.lean), [Epoch.lean](RustSafety/Epoch.lean) |
| 3c | Hazard pointers are safe and keep unfreed memory bounded, but only because readers publish what they use and freers check every thread. | [HazardPop.lean](RustSafety/HazardPop.lean), [Hazard.lean](RustSafety/Hazard.lean) |

A 2017 standard-library bug that let safe code race
([rust-lang/rust#41622](https://github.com/rust-lang/rust/issues/41622)) is
modeled in [DataRace2017.lean](RustSafety/DataRace2017.lean) for the record.
It is **not** part of the argument.

## What a skeptic can still argue

The proofs are checked. What's open to debate is whether each Lean statement
fairly captures what Rust said:

- **"That's not garbage collection."** Some reserve the term for collectors
  built into a language runtime. The proofs don't depend on the label: they
  show safe lock-free code needs runtime coordination between threads,
  whatever you call it.
- **Claim C goes beyond the words.** The Book never says its checks accept
  *every* safe program. That's why Claim B′ is the main result.
- **"No runtime overhead" in Claim B′.** It's read as "readers write nothing
  to shared memory". A compile-time borrow writes nothing, so the reading
  fits, but it is a reading.
- **The models are simplified.** They assume a simple memory model and have
  no `push` or memory reuse. See the technical notes below for why the main
  results survive these simplifications.

## Technical notes

- **Axioms.** No proof contains `sorry`. All proofs use only Lean's standard
  axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **Theorem 0** uses Mathlib's computability library. Programs are lists of
  `alloc`, `free`, `use` and arbitrary computation steps, encoded so that
  "computable" has its standard meaning over all programs. The proof reduces
  from the halting problem.
- **Theorem 2's definition.** A freeing rule is *oblivious* if its decision
  for a thread depends only on the shared stack and that thread's own state.
  Theorem 2′ removes this definition: it ranges over arbitrary code, any
  shared-memory layout, compare-and-swap, and freeing by any thread.
- **What kind of result each is.** Theorem 0 is an undecidability result, in
  the same family as Gödel's and Turing's. Theorems 1 to 3 are not: they are
  impossibility results of the "you can't tell these situations apart" kind,
  like the FLP result in distributed computing.
- **Memory model.** The models assume sequentially consistent memory. The
  impossibility results survive weaker memory models, which only allow more
  behaviors. The safety results for epochs and hazard pointers rely on it;
  real implementations need SeqCst fences.
- **No `push` or reuse,** so no ABA problem. Adding them only adds behaviors,
  so the counterexamples stand.
- **Epoch model** follows Turon's 2015 post introducing crossbeam's epochs
  ([citation](sources/2017/turon-2015-lock-freedom-without-gc.txt)), with an
  unbounded epoch counter instead of one modulo 3.
- **Hazard bound.** The bound of one unfreed node per thread comes from
  scanning after every pop. Real implementations scan less often, so their
  bound is larger, but it still doesn't grow with how long a thread stalls.
- **Leaks are "safe" in Rust** (RFC 1066), so "without a garbage collector" is
  read as including memory actually being freed. Otherwise never freeing
  anything would satisfy it trivially.
- **Scope.** This is about lock-free shared memory. A `Mutex`-protected stack
  that frees at a fixed point is safe.

### Possible extensions

- A bounded, tagged array-pool stack in safe Rust (memory is recycled, not
  freed).
- `push`, memory reuse and ABA.
- Michael–Scott queue; Harris's list under hazard pointers.
- A weak-memory counterexample for hazard pointers without a fence.

## Build

Requires [elan](https://github.com/leanprover/elan); the Lean version is
pinned in `lean-toolchain`. Theorem 0 needs Mathlib. Fetch its prebuilt files
once, then build:

```
lake exe cache get
lake build
```
