/-!
# Theorem 3: epoch-based reclamation blocks on one stalled thread

The claim under examination: Aaron Turon, "Lock-freedom without garbage
collection" (2015), which introduced epoch-based reclamation for Rust in the
crossbeam library (see `sources/2017/turon-2015-lock-freedom-without-gc.txt`).
The post presents epochs as giving lock-free data structures without a
garbage collector.

This file models the scheme exactly as the post describes it:

* a global epoch counter;
* a per-thread "active" flag and local epoch;
* `pin`: set active, copy the global epoch;
* `retire`: put an unlinked node on the garbage list *for the current global
  epoch*;
* `unpin`: clear active (this completes an operation);
* `collect`: if every active thread is in the current epoch, advance the epoch
  and free garbage from two epochs ago.

The post's counter runs modulo 3. Here it is an unbounded natural number,
which is the same up to relabelling and makes "two epochs ago" literal.

## Results

* `stall_no_reclaim` (**Theorem 3a**): once thread `k` is pinned at epoch
  `L` and takes no further steps, then whatever the other threads do, the
  epoch never exceeds `L + 1`, no garbage retired at epoch `L` or later is ever
  freed, and the amount of such garbage never decreases.
* `epoch_stall_unbounded` (**Theorem 3b**): with thread 0 stalled, thread 1
  can complete any number `N` of operations. So the data structure stays
  lock-free, but at least `N` retired nodes remain unfreed. Memory grows
  without bound.
* `no_stall_reclaims`: a sanity check that the same model does free garbage
  when no thread is stalled. The blow-up is caused by the stall, not by the
  model.
-/

namespace RustSafety.Epoch

inductive Act where
  | pin
  | retire
  | unpin
  | collect
  deriving DecidableEq, Repr

structure State (n : Nat) where
  epoch   : Nat
  active  : Fin n → Bool
  localE  : Fin n → Nat
  /-- Retired, not yet freed nodes: `(node id, epoch it was retired in)`. -/
  garbage : List (Nat × Nat)
  /-- Next fresh node id. -/
  fresh   : Nat
  /-- Number of completed operations per thread. -/
  done    : Fin n → Nat

def upd {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

@[simp] theorem upd_same {α n} (f : Fin n → α) (i : Fin n) (a : α) : upd f i a i = a := by
  simp [upd]

theorem upd_other {α n} (f : Fin n → α) {i j : Fin n} (a : α) (h : j ≠ i) :
    upd f i a j = f j := by
  simp [upd, h]

/-- One atomic action by one thread. -/
def step {n : Nat} (s : State n) : Fin n × Act → State n
  | (i, .pin) =>
    if s.active i then s
    else { s with active := upd s.active i true, localE := upd s.localE i s.epoch }
  | (i, .retire) =>
    if s.active i then
      { s with garbage := (s.fresh, s.epoch) :: s.garbage, fresh := s.fresh + 1 }
    else s
  | (i, .unpin) =>
    if s.active i then
      { s with active := upd s.active i false, done := upd s.done i (s.done i + 1) }
    else s
  | (_, .collect) =>
    if ∀ j, s.active j = true → s.localE j = s.epoch then
      -- advance to `epoch + 1`, free garbage retired two or more epochs before it
      { s with epoch := s.epoch + 1,
               garbage := s.garbage.filter (fun g => decide (s.epoch + 1 < g.2 + 2)) }
    else s

def run {n : Nat} (s : State n) : List (Fin n × Act) → State n
  | []      => s
  | a :: as => run (step s a) as

theorem run_append {n} (s : State n) (l₁ l₂ : List (Fin n × Act)) :
    run s (l₁ ++ l₂) = run (run s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a as ih => exact ih _

/-- Unfreed garbage retired at epoch `L` or later. -/
def since (L : Nat) (g : List (Nat × Nat)) : Nat :=
  (g.filter (fun x => decide (L ≤ x.2))).length

theorem since_cons_ge {L e x : Nat} {g : List (Nat × Nat)} (h : L ≤ e) :
    since L ((x, e) :: g) = since L g + 1 := by
  simp [since, h]

theorem since_filter {L : Nat} (p : Nat × Nat → Bool) (g : List (Nat × Nat))
    (hp : ∀ x : Nat × Nat, L ≤ x.2 → p x = true) :
    since L (g.filter p) = since L g := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    by_cases hx : L ≤ x.2
    · simp [since, hx, hp x hx] at ih ⊢; exact ih
    · by_cases hpx : p x = true
      · simp [since, hx, hpx] at ih ⊢; exact ih
      · simp [since, hx, hpx] at ih ⊢; exact ih

/-- Thread `k` is pinned at epoch `L`, and the global epoch is `L` or `L + 1`. -/
structure Inv {n : Nat} (k : Fin n) (L : Nat) (s : State n) : Prop where
  act : s.active k = true
  loc : s.localE k = L
  lo  : L ≤ s.epoch
  hi  : s.epoch ≤ L + 1

/-- A step by any thread other than the stalled one preserves the invariant,
never decreases garbage retired since `L`, and never frees any of it. -/
theorem step_preserves {n} {k : Fin n} {L : Nat} {s : State n} {a : Fin n × Act}
    (hI : Inv k L s) (hk : a.1 ≠ k) :
    Inv k L (step s a) ∧ since L s.garbage ≤ since L (step s a).garbage ∧
      (∀ x ∈ s.garbage, L ≤ x.2 → x ∈ (step s a).garbage) := by
  obtain ⟨i, act⟩ := a
  have hki : k ≠ i := fun h => hk h.symm
  cases act with
  | pin =>
    simp only [step]
    split
    · exact ⟨hI, Nat.le_refl _, fun x hx _ => hx⟩
    · refine ⟨⟨?_, ?_, hI.lo, hI.hi⟩, Nat.le_refl _, fun x hx _ => hx⟩
      · simp only [upd_other _ _ hki]; exact hI.act
      · simp only [upd_other _ _ hki]; exact hI.loc
  | retire =>
    simp only [step]
    split
    · refine ⟨⟨hI.act, hI.loc, hI.lo, hI.hi⟩, ?_, fun x hx _ => List.mem_cons_of_mem _ hx⟩
      simp only [since_cons_ge hI.lo]; omega
    · exact ⟨hI, Nat.le_refl _, fun x hx _ => hx⟩
  | unpin =>
    simp only [step]
    split
    · refine ⟨⟨?_, hI.loc, hI.lo, hI.hi⟩, Nat.le_refl _, fun x hx _ => hx⟩
      simp only [upd_other _ _ hki]; exact hI.act
    · exact ⟨hI, Nat.le_refl _, fun x hx _ => hx⟩
  | collect =>
    simp only [step]
    split
    · rename_i h
      -- the stalled thread is active, so the epoch can only advance from `L`
      have he : s.epoch = L := by rw [← hI.loc]; exact (h k hI.act).symm
      refine ⟨⟨hI.act, hI.loc, by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
      · dsimp only
        rw [since_filter _ _ (by intro x hx; simp only [decide_eq_true_eq]; omega)]
        exact Nat.le_refl _
      · intro x hx hL
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨hx, by omega⟩
    · exact ⟨hI, Nat.le_refl _, fun x hx _ => hx⟩

/-- **Theorem 3a (a stalled thread blocks reclamation).** If thread `k` is
pinned at epoch `L` and the schedule never runs `k` again, then for every such
schedule:
* the global epoch stays at most `L + 1`;
* garbage retired at epoch `L` or later never decreases;
* no node retired at epoch `L` or later is ever freed. -/
theorem stall_no_reclaim {n} {k : Fin n} {L : Nat} (s : State n)
    (sched : List (Fin n × Act)) (hI : Inv k L s) (hk : ∀ a ∈ sched, a.1 ≠ k) :
    (run s sched).epoch ≤ L + 1 ∧
      since L s.garbage ≤ since L (run s sched).garbage ∧
      (∀ x ∈ s.garbage, L ≤ x.2 → x ∈ (run s sched).garbage) := by
  suffices h : Inv k L (run s sched) ∧ since L s.garbage ≤ since L (run s sched).garbage ∧
      (∀ x ∈ s.garbage, L ≤ x.2 → x ∈ (run s sched).garbage) from ⟨h.1.hi, h.2⟩
  induction sched generalizing s with
  | nil => exact ⟨hI, Nat.le_refl _, fun x hx _ => hx⟩
  | cons a as ih =>
    obtain ⟨hI', hle, hmem⟩ := step_preserves hI (hk a (List.mem_cons_self ..))
    obtain ⟨hI'', hle', hmem'⟩ :=
      ih (step s a) hI' (fun b hb => hk b (List.mem_cons_of_mem _ hb))
    exact ⟨hI'', Nat.le_trans hle hle', fun x hx hL => hmem' x (hmem x hx hL) hL⟩

/-! ### Connecting Theorem 3a to reachable states

`stall_no_reclaim` assumes `Inv k L s`. The lemmas below show that `Inv` holds
automatically in every state reachable from a state with nobody pinned,
whenever thread `k` is pinned. So Theorem 3a applies to any real stall. -/

/-- Every pinned thread's local epoch is the global epoch or one behind it. -/
def Good {n : Nat} (s : State n) : Prop :=
  ∀ k, s.active k = true → s.localE k ≤ s.epoch ∧ s.epoch ≤ s.localE k + 1

theorem step_good {n} {s : State n} (hG : Good s) (a : Fin n × Act) : Good (step s a) := by
  obtain ⟨i, act⟩ := a
  intro k hk
  cases act with
  | pin =>
    simp only [step] at hk ⊢
    by_cases h : s.active i = true
    · rw [ite_eq_left h] at hk ⊢; exact hG k hk
    · rw [ite_eq_right h] at hk ⊢
      dsimp only at hk ⊢
      by_cases hki : k = i
      · subst hki; simp only [upd_same]; omega
      · simp only [upd_other _ _ hki] at hk ⊢; exact hG k hk
  | retire =>
    simp only [step] at hk ⊢
    by_cases h : s.active i = true
    · rw [ite_eq_left h] at hk ⊢; exact hG k hk
    · rw [ite_eq_right h] at hk ⊢; exact hG k hk
  | unpin =>
    simp only [step] at hk ⊢
    by_cases h : s.active i = true
    · rw [ite_eq_left h] at hk ⊢
      dsimp only at hk ⊢
      by_cases hki : k = i
      · subst hki; simp at hk
      · simp only [upd_other _ _ hki] at hk ⊢; exact hG k hk
    · rw [ite_eq_right h] at hk ⊢; exact hG k hk
  | collect =>
    simp only [step] at hk ⊢
    by_cases h : ∀ j, s.active j = true → s.localE j = s.epoch
    · rw [ite_eq_left h] at hk ⊢
      dsimp only at hk ⊢
      have := h k hk; omega
    · rw [ite_eq_right h] at hk ⊢; exact hG k hk

theorem run_good {n} {s : State n} (hG : Good s) (sched : List (Fin n × Act)) :
    Good (run s sched) := by
  induction sched generalizing s with
  | nil => exact hG
  | cons a as ih => exact ih (step_good hG a)

/-- In every reachable state, a pinned thread `k` satisfies the hypothesis of
Theorem 3a with `L` = its local epoch. -/
theorem reachable_inv {n} {s₀ : State n} (h₀ : ∀ k, s₀.active k = false)
    (sched : List (Fin n × Act)) (k : Fin n) (hk : (run s₀ sched).active k = true) :
    Inv k ((run s₀ sched).localE k) (run s₀ sched) := by
  have hG : Good s₀ := fun k hk => by rw [h₀ k] at hk; cases hk
  obtain ⟨lo, hi⟩ := run_good hG sched k hk
  exact ⟨hk, rfl, lo, hi⟩

/-- **Theorem 3a for real stalls.** Starting with nobody pinned, run any
schedule. If thread `k` is then pinned at local epoch `L` and never runs
again, then whatever the other threads do, the epoch stays at most `L + 1`
and no node retired at epoch `L` or later is ever freed. -/
theorem reachable_stall_no_reclaim {n} {s₀ : State n} (h₀ : ∀ k, s₀.active k = false)
    (pre post : List (Fin n × Act)) (k : Fin n) (hk : (run s₀ pre).active k = true)
    (hpost : ∀ a ∈ post, a.1 ≠ k) :
    let s := run s₀ pre
    (run s post).epoch ≤ s.localE k + 1 ∧
      (∀ x ∈ s.garbage, s.localE k ≤ x.2 → x ∈ (run s post).garbage) := by
  intro s
  obtain ⟨h1, -, h3⟩ := stall_no_reclaim s post (reachable_inv h₀ pre k hk) hpost
  exact ⟨h1, h3⟩

/-! ### Per-action facts about the operating thread -/

theorem pin_active {n} (s : State n) (i : Fin n) : (step s (i, .pin)).active i = true := by
  simp only [step]; split <;> simp_all

theorem unpin_active {n} (s : State n) (i : Fin n) :
    (step s (i, .unpin)).active i = false := by
  simp only [step]; split <;> simp_all

theorem retire_active {n} (s : State n) (i : Fin n) :
    (step s (i, .retire)).active = s.active := by
  simp only [step]; split <;> rfl

theorem collect_active {n} (s : State n) (i : Fin n) :
    (step s (i, .collect)).active = s.active := by
  simp only [step]; split <;> rfl

theorem pin_done {n} (s : State n) (i : Fin n) : (step s (i, .pin)).done = s.done := by
  simp only [step]; split <;> rfl

theorem retire_done {n} (s : State n) (i : Fin n) : (step s (i, .retire)).done = s.done := by
  simp only [step]; split <;> rfl

theorem collect_done {n} (s : State n) (i : Fin n) :
    (step s (i, .collect)).done = s.done := by
  simp only [step]; split <;> rfl

theorem unpin_done {n} (s : State n) (i : Fin n) (h : s.active i = true) :
    (step s (i, .unpin)).done i = s.done i + 1 := by
  simp [step, h]

theorem retire_since {n} {L : Nat} (s : State n) (i : Fin n)
    (h : s.active i = true) (hL : L ≤ s.epoch) :
    since L (step s (i, .retire)).garbage = since L s.garbage + 1 := by
  simp only [step, h, ite_true]; exact since_cons_ge hL

/-- One complete operation by thread `i` (pin, retire one node, unpin), then
an attempt to collect. -/
def op {n : Nat} (i : Fin n) : List (Fin n × Act) :=
  [(i, .pin), (i, .retire), (i, .unpin), (i, .collect)]

/-- While `k` is stalled, each operation by another thread completes and
leaves at least one more unfreed node. -/
theorem op_progress {n} {k i : Fin n} {L : Nat} (s : State n) (hik : i ≠ k)
    (hI : Inv k L s) :
    Inv k L (run s (op i)) ∧ since L s.garbage + 1 ≤ since L (run s (op i)).garbage ∧
      (run s (op i)).done i = s.done i + 1 := by
  simp only [op, run]
  -- s₁ = after pin
  obtain ⟨I1, g1, -⟩ := step_preserves (a := (i, .pin)) hI hik
  have a1 := pin_active s i
  have d1 := pin_done s i
  -- s₂ = after retire
  obtain ⟨I2, -, -⟩ := step_preserves (a := (i, .retire)) I1 hik
  have g2 := retire_since (L := L) (step s (i, .pin)) i a1 I1.lo
  have a2 : (step (step s (i, .pin)) (i, .retire)).active i = true := by
    rw [retire_active]; exact a1
  have d2 := retire_done (step s (i, .pin)) i
  -- s₃ = after unpin
  obtain ⟨I3, g3, -⟩ := step_preserves (a := (i, .unpin)) I2 hik
  have d3 := unpin_done _ i a2
  -- s₄ = after collect
  obtain ⟨I4, g4, -⟩ := step_preserves (a := (i, .collect)) I3 hik
  have d4 := collect_done (step (step (step s (i, .pin)) (i, .retire)) (i, .unpin)) i
  refine ⟨I4, by omega, ?_⟩
  rw [d4, d3, d2, d1]

/-- `m` operations by thread `i`. -/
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

/-! ### The concrete scenario -/

/-- Two threads, epoch 0, nothing pinned, no garbage. -/
def init : State 2 where
  epoch   := 0
  active  := fun _ => false
  localE  := fun _ => 0
  garbage := []
  fresh   := 0
  done    := fun _ => 0

/-- Thread 0 pins (for example, enters `pop`) and is then descheduled forever. -/
def stalled : State 2 := step init (0, .pin)

theorem stalled_inv : Inv (0 : Fin 2) 0 stalled := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stalled, step, init, upd]

/-- **Theorem 3b (lock-free, yet unbounded garbage).** With thread 0 stalled
while pinned, for every `N` there is a schedule that never runs thread 0, in
which thread 1 completes `N` operations (so the structure stays lock-free),
the global epoch never passes 1, and at least `N` retired nodes remain
unfreed. -/
theorem epoch_stall_unbounded (N : Nat) :
    ∃ sched : List (Fin 2 × Act),
      (∀ a ∈ sched, a.1 ≠ 0) ∧
      (run stalled sched).done 1 = N ∧
      N ≤ since 0 (run stalled sched).garbage ∧
      (run stalled sched).epoch ≤ 1 := by
  refine ⟨ops 1 N, ops_not (by decide) N, ?_⟩
  suffices h : Inv (0 : Fin 2) 0 (run stalled (ops 1 N)) ∧
      (run stalled (ops 1 N)).done 1 = N ∧ N ≤ since 0 (run stalled (ops 1 N)).garbage by
    exact ⟨h.2.1, h.2.2, h.1.hi⟩
  induction N with
  | zero =>
    refine ⟨stalled_inv, ?_, Nat.zero_le _⟩
    simp [ops, run, stalled, step, init]
  | succ m ih =>
    obtain ⟨I, d, g⟩ := ih
    simp only [ops, run_append]
    obtain ⟨I', g', d'⟩ := op_progress (k := 0) (i := 1) _ (by decide) I
    exact ⟨I', by omega, by omega⟩

/-- Sanity check: without a stall the same scheme does reclaim. After two
operations by thread 1, with nobody else pinned, only one node is left. The
first was freed. -/
theorem no_stall_reclaims : (run init (ops 1 2)).garbage = [(1, 1)] := by
  decide

end RustSafety.Epoch
