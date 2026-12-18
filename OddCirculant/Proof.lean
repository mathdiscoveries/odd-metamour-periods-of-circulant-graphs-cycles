/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddCirculant.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Common
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

section
/-!
# Helper Definitions for Circulant Reduction

The specification definitions `metamourGraph`, `signedDoublingSet`, and `Sym`
are imported from `OddCirculant.Defs` (matching `Challenge.lean` verbatim).
This section defines the internal sumset helpers `closedSumset` and `twoStepSet`.

-/

namespace OddMetamourPeriodsOfCirculantGraphsCycles

open SimpleGraph Function

/-- The closed sumset `A + A` with `A = S ∪ {0}`. For a connection
set `S` this is the set of differences `y - x` with `d(x, y) ≤ 2` in
`Cay(Z_n, S)`. -/
def closedSumset {n : ℕ} (S : Finset (ZMod n)) : Finset (ZMod n) :=
  (insert 0 S ×ˢ insert 0 S).image fun ab => ab.1 + ab.2

/-- The set map `D(S) = (A + A) ∖ A` with `A = S ∪ {0}`. By
Lemma L1, `M(Cay(Z_n, S)) = Cay(Z_n, D(S))`. -/
def twoStepSet {n : ℕ} (S : Finset (ZMod n)) : Finset (ZMod n) :=
  closedSumset S \ insert 0 S

end OddMetamourPeriodsOfCirculantGraphsCycles
end

section
/-!
# Circulant reduction (Lemma L1) and the graph/set transfer

* `mem_closedSumset`, `mem_twoStepSet`: membership in `A + A` and `D(S)`.
* `circulantGraph_adj_iff`: for a connection set, `x ~ y` iff `y - x ∈ S`.
* `edist_eq_two_iff_mem_twoStepSet` and `metamourGraph_circulantGraph_eq`
  (Lemma L1): `M(Cay(Z_n, S)) = Cay(Z_n, D(S))`.
* `twoStepSet_conn`, `iterate_conn`: `D` preserves connection sets.
* `circulantGraph_injOn`: a connection set is determined by its circulant.
* `minimalPeriod_metamour_eq`, `mem_periodicPts_metamour_iff`: the exact period
  of `Cay(Z_n, S)` under the metamour map equals the exact period of `S`
  under `D`.
* `circulantGraph_connected_of_isUnit_mem`: a circulant whose connection set
  contains a unit is connected.

-/

namespace OddMetamourPeriodsOfCirculantGraphsCycles

open SimpleGraph Function

variable {n : ℕ}

theorem mem_closedSumset {S : Finset (ZMod n)} {x : ZMod n} :
    x ∈ closedSumset S ↔ ∃ a ∈ insert 0 S, ∃ b ∈ insert 0 S, a + b = x := by
  simp only [closedSumset, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem mem_twoStepSet {S : Finset (ZMod n)} {x : ZMod n} :
    x ∈ twoStepSet S ↔ x ∈ closedSumset S ∧ x ≠ 0 ∧ x ∉ S := by
  simp [twoStepSet, Finset.mem_sdiff, Finset.mem_insert, not_or]

theorem zero_mem_closedSumset (S : Finset (ZMod n)) : (0 : ZMod n) ∈ closedSumset S :=
  mem_closedSumset.mpr ⟨0, Finset.mem_insert_self _ _, 0, Finset.mem_insert_self _ _, add_zero 0⟩

theorem mem_closedSumset_of_mem {S : Finset (ZMod n)} {x : ZMod n} (hx : x ∈ S) :
    x ∈ closedSumset S :=
  mem_closedSumset.mpr
    ⟨x, Finset.mem_insert_of_mem hx, 0, Finset.mem_insert_self _ _, add_zero x⟩

theorem zero_notMem_twoStepSet (S : Finset (ZMod n)) : (0 : ZMod n) ∉ twoStepSet S := by
  simp [mem_twoStepSet]

theorem twoStepSet_empty : twoStepSet (∅ : Finset (ZMod n)) = ∅ := by
  ext x
  simp only [mem_twoStepSet, mem_closedSumset, insert_empty_eq, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  rintro ⟨a, rfl, b, rfl, rfl⟩
  simp

theorem twoStepSet_iterate_empty (j : ℕ) : twoStepSet^[j] (∅ : Finset (ZMod n)) = ∅ :=
  Function.iterate_fixed twoStepSet_empty j

/-- `D(S) ∩ S = ∅` (Lemma L5). -/
theorem disjoint_twoStepSet (S : Finset (ZMod n)) : Disjoint S (twoStepSet S) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (mem_twoStepSet.mp hx').2.2 hx

/-- `D` maps connection sets to connection sets (Lemma L1, second part). -/
theorem neg_mem_twoStepSet {S : Finset (ZMod n)} (hS : ∀ s ∈ S, -s ∈ S) {x : ZMod n}
    (hx : x ∈ twoStepSet S) : -x ∈ twoStepSet S := by
  have hneg : ∀ y ∈ insert 0 S, -y ∈ insert 0 S := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp
    · exact Finset.mem_insert_of_mem (hS y hy)
  obtain ⟨hxA, hx0, hxS⟩ := mem_twoStepSet.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_closedSumset.mp hxA
  refine mem_twoStepSet.mpr ⟨mem_closedSumset.mpr ⟨-a, hneg a ha, -b, hneg b hb, by abel⟩,
    neg_ne_zero.mpr hx0, fun h => hxS ?_⟩
  simpa using hS _ h

theorem iterate_conn {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S) (hS : ∀ s ∈ S, -s ∈ S)
    (j : ℕ) :
    (0 : ZMod n) ∉ twoStepSet^[j] S ∧ ∀ s ∈ twoStepSet^[j] S, -s ∈ twoStepSet^[j] S := by
  induction j with
  | zero => exact ⟨hS0, hS⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨zero_notMem_twoStepSet _, fun s hs => neg_mem_twoStepSet ih.2 hs⟩

/-- For a connection set `S`, `x ~ y` in `Cay(Z_n, S)` iff `y - x ∈ S`. -/
theorem circulantGraph_adj_iff {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) (x y : ZMod n) :
    (circulantGraph (S : Set (ZMod n))).Adj x y ↔ y - x ∈ S := by
  rw [circulantGraph_adj]
  simp only [Finset.mem_coe]
  constructor
  · rintro ⟨-, h | h⟩
    · simpa using hS _ h
    · exact h
  · intro h
    refine ⟨fun hxy => ?_, Or.inr h⟩
    subst hxy
    simp at h
    exact hS0 h

/-- Distance exactly `2` in a circulant is membership of the difference in
`D(S)`. -/
theorem edist_eq_two_iff_mem_twoStepSet {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) (x y : ZMod n) :
    (circulantGraph (S : Set (ZMod n))).edist x y = 2 ↔ y - x ∈ twoStepSet S := by
  rw [edist_eq_two_iff, mem_twoStepSet, mem_closedSumset]
  simp only [circulantGraph_adj_iff hS0 hS]
  constructor
  · rintro ⟨hne, hnadj, w, hw⟩
    rw [mem_commonNeighbors, circulantGraph_adj_iff hS0 hS,
      circulantGraph_adj_iff hS0 hS] at hw
    refine ⟨⟨w - x, Finset.mem_insert_of_mem hw.1, y - w, Finset.mem_insert_of_mem ?_,
      by abel⟩, sub_ne_zero.mpr hne.symm, hnadj⟩
    simpa using hS _ hw.2
  · rintro ⟨⟨a, ha, b, hb, hab⟩, hne, hnS⟩
    have ha' : a ∈ S := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact absurd (by rw [← hab, add_zero]) hne
        · exact absurd (by rw [← hab, zero_add]; exact hb) hnS
      · exact ha
    have hb' : b ∈ S := by
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact absurd (by rw [← hab, add_zero]; exact ha') hnS
      · exact hb
    refine ⟨fun h => hne (by simp [h]), hnS, x + a, ?_⟩
    rw [mem_commonNeighbors, circulantGraph_adj_iff hS0 hS, circulantGraph_adj_iff hS0 hS]
    refine ⟨by simpa using ha', ?_⟩
    have : x + a - y = -b := by
      have h' : y = x + (a + b) := by rw [hab]; abel
      rw [h']; abel
    rw [this]
    exact hS _ hb'

/-- **Lemma L1.** `M(Cay(Z_n, S)) = Cay(Z_n, D(S))` for a connection set `S`. -/
theorem metamourGraph_circulantGraph_eq {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) :
    metamourGraph (circulantGraph (S : Set (ZMod n))) =
      circulantGraph (twoStepSet S : Set (ZMod n)) := by
  ext x y
  rw [metamourGraph, fromRel_adj, circulantGraph_adj]
  simp only [edist_eq_two_iff_mem_twoStepSet hS0 hS, Finset.mem_coe]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inr h⟩
    · exact ⟨hne, Or.inl h⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inr h⟩
    · exact ⟨hne, Or.inl h⟩

theorem metamourGraph_iterate_circulantGraph {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) (j : ℕ) :
    metamourGraph^[j] (circulantGraph (S : Set (ZMod n))) =
      circulantGraph ((twoStepSet^[j] S : Finset (ZMod n)) : Set (ZMod n)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      metamourGraph_circulantGraph_eq (iterate_conn hS0 hS j).1 (iterate_conn hS0 hS j).2]

/-- A connection set is determined by its circulant graph. -/
theorem circulantGraph_injOn {S T : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) (hT0 : (0 : ZMod n) ∉ T) (hT : ∀ t ∈ T, -t ∈ T)
    (h : circulantGraph (S : Set (ZMod n)) = circulantGraph (T : Set (ZMod n))) : S = T := by
  ext x
  have hS' := circulantGraph_adj_iff hS0 hS 0 x
  have hT' := circulantGraph_adj_iff hT0 hT 0 x
  rw [h, sub_zero] at hS'
  rw [sub_zero] at hT'
  rw [← hS', hT']

theorem isPeriodicPt_metamour_iff {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) (j : ℕ) :
    IsPeriodicPt metamourGraph j (circulantGraph (S : Set (ZMod n))) ↔
      IsPeriodicPt twoStepSet j S := by
  unfold IsPeriodicPt IsFixedPt
  rw [metamourGraph_iterate_circulantGraph hS0 hS j]
  constructor
  · exact circulantGraph_injOn (iterate_conn hS0 hS j).1 (iterate_conn hS0 hS j).2 hS0 hS
  · intro h
    rw [h]

/-- The exact metamour period of `Cay(Z_n, S)` is the exact period of `S`
under `D`. -/
theorem minimalPeriod_metamour_eq {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) :
    minimalPeriod metamourGraph (circulantGraph (S : Set (ZMod n))) =
      minimalPeriod twoStepSet S :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun j => isPeriodicPt_metamour_iff hS0 hS j

theorem mem_periodicPts_metamour_iff {S : Finset (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hS : ∀ s ∈ S, -s ∈ S) :
    circulantGraph (S : Set (ZMod n)) ∈ periodicPts metamourGraph ↔
      S ∈ periodicPts twoStepSet := by
  rw [← minimalPeriod_pos_iff_mem_periodicPts, ← minimalPeriod_pos_iff_mem_periodicPts,
    minimalPeriod_metamour_eq hS0 hS]

/-- A circulant whose connection set contains a unit is connected. -/
theorem circulantGraph_connected_of_isUnit_mem {S : Finset (ZMod n)} {c : ZMod n}
    (hc : IsUnit c) (hcS : c ∈ S) : (circulantGraph (S : Set (ZMod n))).Connected := by
  have step : ∀ x : ZMod n, (circulantGraph (S : Set (ZMod n))).Reachable x (x + c) := by
    intro x
    by_cases h : x = x + c
    · rw [← h]
    · refine Adj.reachable ?_
      rw [circulantGraph_adj]
      exact ⟨h, Or.inr (by simpa using hcS)⟩
  have key : ∀ m : ℤ, (circulantGraph (S : Set (ZMod n))).Reachable 0 ((m : ZMod n) * c) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have h : (((m : ℤ) + 1 : ℤ) : ZMod n) * c = ((m : ℤ) : ZMod n) * c + c := by
        push_cast; ring
      rw [h]
      exact ih.trans (step _)
    | pred m ih =>
      have h : ((-(m : ℤ) : ℤ) : ZMod n) * c = ((-(m : ℤ) - 1 : ℤ) : ZMod n) * c + c := by
        push_cast; ring
      rw [h] at ih
      exact ih.trans (step _).symm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun x => ?_⟩
  have hx : x = ((ZMod.cast (x * ((hc.unit⁻¹ : (ZMod n)ˣ) : ZMod n)) : ℤ) : ZMod n) * c := by
    rw [ZMod.intCast_zmod_cast, mul_assoc, IsUnit.val_inv_mul, mul_one]
  rw [hx]
  exact key _

/-- The empty circulant on `Z_n`, `n ≥ 2`, is disconnected. -/
theorem circulantGraph_empty_not_connected (hn : 2 ≤ n) :
    ¬ (circulantGraph ((∅ : Finset (ZMod n)) : Set (ZMod n))).Connected := by
  intro h
  have hb : circulantGraph ((∅ : Finset (ZMod n)) : Set (ZMod n)) = ⊥ := by
    ext x y
    simp [circulantGraph_adj]
  have hr := h.preconnected (0 : ZMod n) 1
  rw [hb, reachable_bot] at hr
  have : Fact (1 < n) := ⟨by omega⟩
  exact zero_ne_one hr

end OddMetamourPeriodsOfCirculantGraphsCycles
end

section
/-!
# Cycles (Theorem A, parts 1 and 2)

* `twoStepSet_pair`: `D({±a}) = {±2a}` for a unit `a` of `Z_n`, `n ≥ 5` odd.
* `isLeast_minimalPeriod_pair`: the exact period of `{±a}` under `D` is the
  signed doubling order `μ(n)`.
* `pair_notMem_periodicPts`: for `n` even (or `n = 3`) the pair `{±a}` never
  returns.

-/

namespace OddMetamourPeriodsOfCirculantGraphsCycles

open SimpleGraph Function

variable {n : ℕ}

theorem pair_eq_pair_iff {x y : ZMod n} :
    ({y, -y} : Finset (ZMod n)) = {x, -x} ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    have : y ∈ ({x, -x} : Finset (ZMod n)) := h ▸ Finset.mem_insert_self _ _
    simpa using this
  · rintro (rfl | rfl)
    · rfl
    · rw [neg_neg, Finset.pair_comm]

/-- `{±a}` is a connection set when `a ≠ 0`. -/
theorem pair_conn {a : ZMod n} (ha0 : a ≠ 0) :
    (0 : ZMod n) ∉ ({a, -a} : Finset (ZMod n)) ∧
      ∀ s ∈ ({a, -a} : Finset (ZMod n)), -s ∈ ({a, -a} : Finset (ZMod n)) := by
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => ha0 h.symm, fun h => ha0 (neg_eq_zero.mp h.symm)⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · right; rfl
    · left; rw [neg_neg]

theorem isUnit_two_of_odd (hodd : Odd n) : IsUnit (2 : ZMod n) := by
  have := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  simpa using this

theorem twoStepSet_pair (hn : 5 ≤ n) (hodd : Odd n) {a : ZMod n} (ha : IsUnit a) :
    twoStepSet ({a, -a} : Finset (ZMod n)) = {2 * a, -(2 * a)} := by
  have : Fact (1 < n) := ⟨by omega⟩
  have ha0 : a ≠ 0 := ha.ne_zero
  have h2u := isUnit_two_of_odd hodd
  have h3 : (3 : ZMod n) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 n).mp h')
    omega
  have e0 : 2 * a ≠ 0 := (h2u.mul ha).ne_zero
  have e1 : 2 * a ≠ a := fun h => ha0 (by linear_combination h)
  have e2 : 2 * a ≠ -a := by
    intro h
    have : (3 : ZMod n) * a = 0 := by linear_combination h
    exact h3 (ha.mul_left_eq_zero.mp this)
  ext x
  simp only [mem_twoStepSet, mem_closedSumset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨b, hb, c, hc, rfl⟩, h0, hS⟩
    rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      first
        | (left; ring1)
        | (right; ring1)
        | (exfalso; simp_all)
  · rintro (rfl | rfl)
    · refine ⟨⟨a, Or.inr (Or.inl rfl), a, Or.inr (Or.inl rfl), by ring⟩, e0, ?_⟩
      rintro (h | h)
      · exact e1 h
      · exact e2 h
    · refine ⟨⟨-a, Or.inr (Or.inr rfl), -a, Or.inr (Or.inr rfl), by ring⟩,
        neg_ne_zero.mpr e0, ?_⟩
      rintro (h | h)
      · exact e2 (by rw [← neg_neg (2 * a), h])
      · exact e1 (neg_injective h)

theorem twoStepSet_iterate_pair (hn : 5 ≤ n) (hodd : Odd n) {a : ZMod n} (ha : IsUnit a)
    (j : ℕ) :
    twoStepSet^[j] ({a, -a} : Finset (ZMod n)) = {2 ^ j * a, -(2 ^ j * a)} := by
  have h2u := isUnit_two_of_odd hodd
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, twoStepSet_pair hn hodd ((h2u.pow j).mul ha),
      pow_succ', mul_assoc]

theorem isPeriodicPt_pair_iff (hn : 5 ≤ n) (hodd : Odd n) {a : ZMod n} (ha : IsUnit a)
    (j : ℕ) :
    IsPeriodicPt twoStepSet j ({a, -a} : Finset (ZMod n)) ↔
      (2 ^ j ≡ 1 [ZMOD n] ∨ 2 ^ j ≡ -1 [ZMOD n]) := by
  unfold IsPeriodicPt IsFixedPt
  rw [twoStepSet_iterate_pair hn hodd ha j, pair_eq_pair_iff, ← ZMod.intCast_eq_intCast_iff,
    ← ZMod.intCast_eq_intCast_iff]
  push_cast
  have e1 : 2 ^ j * a = a ↔ (2 : ZMod n) ^ j = 1 := by
    constructor
    · intro h
      exact ha.mul_left_inj.mp (by rw [one_mul]; exact h)
    · intro h
      rw [h, one_mul]
  have e2 : 2 ^ j * a = -a ↔ (2 : ZMod n) ^ j = -1 := by
    constructor
    · intro h
      exact ha.mul_left_inj.mp (by rw [neg_one_mul]; exact h)
    · intro h
      rw [h, neg_one_mul]
  rw [e1, e2]

theorem pair_mem_periodicPts (hn : 5 ≤ n) (hodd : Odd n) {a : ZMod n} (ha : IsUnit a) :
    ({a, -a} : Finset (ZMod n)) ∈ periodicPts twoStepSet := by
  have : NeZero n := ⟨by omega⟩
  have h2u := isUnit_two_of_odd hodd
  refine mk_mem_periodicPts ((Nat.totient_pos (n := n)).mpr (by omega))
    ((isPeriodicPt_pair_iff hn hodd ha _).mpr (Or.inl ?_))
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  have h := congrArg Units.val (ZMod.pow_totient h2u.unit)
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
  exact h

/-- The exact period of `{±a}` under `D` is `μ(n)`. -/
theorem isLeast_minimalPeriod_pair (hn : 5 ≤ n) (hodd : Odd n) {a : ZMod n} (ha : IsUnit a) :
    IsLeast (signedDoublingSet n) (minimalPeriod twoStepSet ({a, -a} : Finset (ZMod n))) := by
  have hP := pair_mem_periodicPts hn hodd ha
  refine ⟨⟨minimalPeriod_pos_of_mem_periodicPts hP,
    (isPeriodicPt_pair_iff hn hodd ha _).mp (isPeriodicPt_minimalPeriod _ _)⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  exact IsPeriodicPt.minimalPeriod_le hj ((isPeriodicPt_pair_iff hn hodd ha j).mpr hj')

/-- `μ(n) ≥ 2` for `n ≥ 5`. -/
theorem two_le_of_isLeast_signedDoublingSet (hn : 5 ≤ n) {m : ℕ}
    (hm : IsLeast (signedDoublingSet n) m) : 2 ≤ m := by
  obtain ⟨⟨hm0, hm1⟩, -⟩ := hm
  by_contra h
  obtain rfl : m = 1 := by omega
  rcases hm1 with h1 | h1
  · have h' : (n : ℤ) ∣ 1 := by
      have := Int.ModEq.dvd h1
      norm_num at this
      exact this
    have := Int.le_of_dvd (by norm_num) h'
    omega
  · have h' : (n : ℤ) ∣ 3 := by
      have := Int.ModEq.dvd h1
      norm_num at this
      exact this
    have := Int.le_of_dvd (by norm_num) h'
    omega

/-- In `Z_3`, `D({±a}) = ∅` for `a ≠ 0`. -/
theorem twoStepSet_pair_three : ∀ b : ZMod 3, b ≠ 0 →
    twoStepSet ({b, -b} : Finset (ZMod 3)) = ∅ := by
  decide

/-- Every element of `D(T)` is a double when every element of `T` is. -/
theorem twoStepSet_doubles {T : Finset (ZMod n)} (hT : ∀ x ∈ T, ∃ y, x = 2 * y) :
    ∀ x ∈ twoStepSet T, ∃ y, x = 2 * y := by
  have h0 : ∀ x ∈ insert 0 T, ∃ y, x = 2 * y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨0, by ring⟩
    · exact hT x hx
  intro x hx
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_closedSumset.mp (mem_twoStepSet.mp hx).1
  obtain ⟨y, rfl⟩ := h0 b hb
  obtain ⟨z, rfl⟩ := h0 c hc
  exact ⟨y + z, by ring⟩

theorem twoStepSet_pair_doubles (a : ZMod n) :
    ∀ x ∈ twoStepSet ({a, -a} : Finset (ZMod n)), ∃ y, x = 2 * y := by
  intro x hx
  simp only [mem_twoStepSet, mem_closedSumset, Finset.mem_insert, Finset.mem_singleton] at hx
  obtain ⟨⟨b, hb, c, hc, rfl⟩, h0, hS⟩ := hx
  rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    first
      | exact ⟨_, (two_mul _).symm⟩
      | (exfalso; simp_all)

/-- **Theorem A(2), set level.** -/
theorem pair_notMem_periodicPts (hn : (3 ≤ n ∧ Even n) ∨ n = 3) {a : ZMod n}
    (ha : IsUnit a) : ({a, -a} : Finset (ZMod n)) ∉ periodicPts twoStepSet := by
  rcases hn with ⟨hn3, hev⟩ | rfl
  · intro hP
    obtain ⟨j, hj, hper⟩ := mem_periodicPts.mp hP
    have hall : ∀ i, ∀ x ∈ twoStepSet^[i + 1] ({a, -a} : Finset (ZMod n)), ∃ y, x = 2 * y := by
      intro i
      induction i with
      | zero => exact twoStepSet_pair_doubles a
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact twoStepSet_doubles ih
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hmem : a ∈ twoStepSet^[i + 1] ({a, -a} : Finset (ZMod n)) := by
      rw [hper.eq]
      exact Finset.mem_insert_self _ _
    obtain ⟨y, hy⟩ := hall i a hmem
    have h2 : IsUnit (2 : ZMod n) := isUnit_of_mul_isUnit_left (hy ▸ ha)
    have hc := (ZMod.isUnit_iff_coprime 2 n).mp (by simpa using h2)
    rw [Nat.coprime_two_left] at hc
    exact (Nat.not_even_iff_odd.mpr hc) hev
  · have ha0 : a ≠ 0 := ha.ne_zero
    intro hP
    obtain ⟨j, hj, hper⟩ := mem_periodicPts.mp hP
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hE : twoStepSet^[i + 1] ({a, -a} : Finset (ZMod 3)) = ∅ := by
      rw [Function.iterate_succ_apply, twoStepSet_pair_three a ha0, twoStepSet_iterate_empty]
    have h := hper.eq
    rw [hE] at h
    exact Finset.insert_ne_empty _ _ h.symm

end OddMetamourPeriodsOfCirculantGraphsCycles
end

section
/-!
# The square of the 11-cycle (Theorem A, part 3)

The orbit `{±1,±2} → {±3,±4} → {±1,±5} → {±2,±4} → {±3,±5} → {±1,±2}` of `D`
in `Z_11`, its exact length `5`, and the fact that its states are exactly the
five labelled dilates `c·{±1, ±2}`, `c ∈ Z_11^×`. All finite computations are
checked by `decide` in the kernel.

-/

namespace OddMetamourPeriodsOfCirculantGraphsCycles

open SimpleGraph Function

theorem eleven_D0 : twoStepSet ({1, -1, 2, -2} : Finset (ZMod 11)) = {3, -3, 4, -4} := by
  decide

theorem eleven_D1 : twoStepSet ({3, -3, 4, -4} : Finset (ZMod 11)) = {1, -1, 5, -5} := by
  decide

theorem eleven_D2 : twoStepSet ({1, -1, 5, -5} : Finset (ZMod 11)) = {2, -2, 4, -4} := by
  decide

theorem eleven_D3 : twoStepSet ({2, -2, 4, -4} : Finset (ZMod 11)) = {3, -3, 5, -5} := by
  decide

theorem eleven_D4 : twoStepSet ({3, -3, 5, -5} : Finset (ZMod 11)) = {1, -1, 2, -2} := by
  decide

theorem eleven_dilate_four :
    twoStepSet ({1, -1, 2, -2} : Finset (ZMod 11)) =
      ({1, -1, 2, -2} : Finset (ZMod 11)).image (fun x => 4 * x) := by
  decide

theorem eleven_it1 :
    twoStepSet^[1] ({1, -1, 2, -2} : Finset (ZMod 11)) = {3, -3, 4, -4} :=
  eleven_D0

theorem eleven_it2 :
    twoStepSet^[2] ({1, -1, 2, -2} : Finset (ZMod 11)) = {1, -1, 5, -5} := by
  show twoStepSet (twoStepSet _) = _
  rw [eleven_D0, eleven_D1]

theorem eleven_it3 :
    twoStepSet^[3] ({1, -1, 2, -2} : Finset (ZMod 11)) = {2, -2, 4, -4} := by
  show twoStepSet (twoStepSet (twoStepSet _)) = _
  rw [eleven_D0, eleven_D1, eleven_D2]

theorem eleven_it4 :
    twoStepSet^[4] ({1, -1, 2, -2} : Finset (ZMod 11)) = {3, -3, 5, -5} := by
  show twoStepSet (twoStepSet (twoStepSet (twoStepSet _))) = _
  rw [eleven_D0, eleven_D1, eleven_D2, eleven_D3]

theorem eleven_it5 :
    twoStepSet^[5] ({1, -1, 2, -2} : Finset (ZMod 11)) = {1, -1, 2, -2} := by
  show twoStepSet (twoStepSet (twoStepSet (twoStepSet (twoStepSet _)))) = _
  rw [eleven_D0, eleven_D1, eleven_D2, eleven_D3, eleven_D4]

theorem eleven_minimalPeriod :
    minimalPeriod twoStepSet ({1, -1, 2, -2} : Finset (ZMod 11)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine minimalPeriod_eq_prime eleven_it5 ?_
  show ¬ twoStepSet _ = _
  rw [eleven_D0]
  decide

theorem eleven_mem_periodicPts :
    ({1, -1, 2, -2} : Finset (ZMod 11)) ∈ periodicPts twoStepSet := by
  rw [← minimalPeriod_pos_iff_mem_periodicPts, eleven_minimalPeriod]
  norm_num

theorem eleven_conn :
    (0 : ZMod 11) ∉ ({1, -1, 2, -2} : Finset (ZMod 11)) ∧
      ∀ s ∈ ({1, -1, 2, -2} : Finset (ZMod 11)), -s ∈ ({1, -1, 2, -2} : Finset (ZMod 11)) := by
  decide

/-- The five dilates `c·{±1, ±2}` are exactly the five orbit states. -/
theorem eleven_dilate_cases : ∀ c : ZMod 11, c ≠ 0 →
    ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) = {1, -1, 2, -2} ∨
      ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) = {3, -3, 4, -4} ∨
      ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) = {1, -1, 5, -5} ∨
      ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) = {2, -2, 4, -4} ∨
      ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) = {3, -3, 5, -5} := by
  decide

theorem eleven_exists_iterate {c : ZMod 11} (hc : IsUnit c) :
    ∃ j, twoStepSet^[j] ({1, -1, 2, -2} : Finset (ZMod 11)) =
      ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rcases eleven_dilate_cases c hc.ne_zero with h | h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, by rw [eleven_it1, h]⟩
  · exact ⟨2, by rw [eleven_it2, h]⟩
  · exact ⟨3, by rw [eleven_it3, h]⟩
  · exact ⟨4, by rw [eleven_it4, h]⟩

theorem eleven_range :
    Set.range (fun j : ℕ => twoStepSet^[j] ({1, -1, 2, -2} : Finset (ZMod 11))) =
      {T : Finset (ZMod 11) | ∃ c : ZMod 11, IsUnit c ∧ T = {c, -c, 2 * c, -(2 * c)}} := by
  ext T
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    rw [← iterate_mod_minimalPeriod_eq, eleven_minimalPeriod]
    have h5 : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
    generalize j % 5 = r at h5 ⊢
    interval_cases r
    · exact ⟨1, isUnit_one, by decide⟩
    · exact ⟨4, IsUnit.of_mul_eq_one (3 : ZMod 11) (by decide), by rw [eleven_it1]; decide⟩
    · exact ⟨5, IsUnit.of_mul_eq_one (9 : ZMod 11) (by decide), by rw [eleven_it2]; decide⟩
    · exact ⟨9, IsUnit.of_mul_eq_one (5 : ZMod 11) (by decide), by rw [eleven_it3]; decide⟩
    · exact ⟨3, IsUnit.of_mul_eq_one (4 : ZMod 11) (by decide), by rw [eleven_it4]; decide⟩
  · rintro ⟨c, hc, rfl⟩
    exact eleven_exists_iterate hc

/-- Each dilate `c·{±1, ±2}` is a connection set. -/
theorem eleven_dilate_conn {c : ZMod 11} (hc : IsUnit c) :
    (0 : ZMod 11) ∉ ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) ∧
      ∀ s ∈ ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)),
        -s ∈ ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) := by
  obtain ⟨j, hj⟩ := eleven_exists_iterate hc
  rw [← hj]
  exact iterate_conn eleven_conn.1 eleven_conn.2 j

/-- Each dilate `c·{±1, ±2}` has exact period `5` under `D`. -/
theorem eleven_dilate_minimalPeriod {c : ZMod 11} (hc : IsUnit c) :
    minimalPeriod twoStepSet ({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) = 5 := by
  obtain ⟨j, hj⟩ := eleven_exists_iterate hc
  rw [← hj, minimalPeriod_apply_iterate eleven_mem_periodicPts, eleven_minimalPeriod]

/-- Each dilate `Cay(Z_11, c·{±1, ±2})` has exact metamour period `5`. -/
theorem eleven_dilate_metamour {c : ZMod 11} (hc : IsUnit c) :
    minimalPeriod metamourGraph
        (circulantGraph (({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) : Set (ZMod 11))) = 5 := by
  rw [minimalPeriod_metamour_eq (eleven_dilate_conn hc).1 (eleven_dilate_conn hc).2,
    eleven_dilate_minimalPeriod hc]

theorem eleven_dilate_connected {c : ZMod 11} (hc : IsUnit c) :
    (circulantGraph
      (({c, -c, 2 * c, -(2 * c)} : Finset (ZMod 11)) : Set (ZMod 11))).Connected :=
  circulantGraph_connected_of_isUnit_mem hc (Finset.mem_insert_self _ _)

end OddMetamourPeriodsOfCirculantGraphsCycles
end

section
/-!
# Arithmetic and progression helpers (`PrimeOrbit`) for the odd-period classification

This section supplies shared set, cardinality, integer-congruence, and centred-progression
helpers in namespace `PrimeOrbit` (including `closedSumset_eq_add`, `card_twoStepSet_add`,
`Far`, `PrimeOrbit.int_core`, `prime_eq_eleven`, `eq_pair_of_image`, `eq_quad_of_image`,
and `far_of_mem_twoStepSet`) used by the unconditional all-`n` odd-period classification
(`OddCirculant.classification`) proved later in this file.

The proposition `VosperSymm` below is retained as an unused auxiliary definition; the
unconditional proof in this file instead establishes the finite Kneser sumset inequality
(`OddCirculant.kneser`) and finite-group 2-atom rigidity (`OddCirculant.Atoms.structure_of_self`)
self-contained and invokes `PrimeOrbit.int_core` to force `u = 1` or `(u = 2, p = 11)` in the
odd-period classification.

-/

namespace OddMetamourPeriodsOfCirculantGraphsCycles

open scoped Pointwise
open Function

/-- Symmetric form of Vosper's theorem stated as an auxiliary proposition (not invoked by the
unconditional proof below, which uses the self-contained Kneser and 2-atom development in this file). -/
def VosperSymm : Prop :=
  ∀ {p : ℕ} (_ : p.Prime) (A : Finset (ZMod p)), (0 : ZMod p) ∈ A → (∀ x ∈ A, -x ∈ A) →
    3 ≤ A.card → (A + A).card = 2 * A.card - 1 → (A + A).card + 2 ≤ p →
    ∃ (d : ZMod p) (u : ℕ), d ≠ 0 ∧ A.card = 2 * u + 1 ∧
      A = (Finset.Icc (-(u : ℤ)) u).image (fun j : ℤ => (j : ZMod p) * d)

namespace PrimeOrbit

variable {p : ℕ}

theorem closedSumset_eq_add (S : Finset (ZMod p)) :
    closedSumset S = insert 0 S + insert 0 S := by
  rw [closedSumset, Finset.add_def]

theorem mem_closedSumset {S : Finset (ZMod p)} {x : ZMod p} :
    x ∈ closedSumset S ↔ ∃ a ∈ insert 0 S, ∃ b ∈ insert 0 S, a + b = x := by
  rw [closedSumset_eq_add, Finset.mem_add]

theorem insert_subset_closedSumset (S : Finset (ZMod p)) :
    insert 0 S ⊆ closedSumset S := fun x hx =>
  mem_closedSumset.2 ⟨x, hx, 0, Finset.mem_insert_self _ _, add_zero x⟩

theorem zero_notMem_twoStepSet (S : Finset (ZMod p)) :
    (0 : ZMod p) ∉ twoStepSet S := by
  simp [twoStepSet]

theorem neg_mem_twoStepSet {S : Finset (ZMod p)} (hS : ∀ s ∈ S, -s ∈ S) :
    ∀ x ∈ twoStepSet S, -x ∈ twoStepSet S := by
  have hA : ∀ a ∈ insert (0 : ZMod p) S, -a ∈ insert 0 S := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · simp
    · exact Finset.mem_insert_of_mem (hS a ha)
  intro x hx
  rw [twoStepSet, Finset.mem_sdiff] at hx ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_closedSumset.1 hx1
  refine ⟨mem_closedSumset.2 ⟨-a, hA a ha, -b, hA b hb, by ring⟩, fun h => hx2 ?_⟩
  simpa using hA _ h

theorem card_twoStepSet_add (S : Finset (ZMod p)) :
    (twoStepSet S).card + (insert 0 S).card = (closedSumset S).card :=
  Finset.card_sdiff_add_card_eq_card (insert_subset_closedSumset S)

theorem zero_notMem_iterate {S : Finset (ZMod p)} (hS0 : (0 : ZMod p) ∉ S) (i : ℕ) :
    (0 : ZMod p) ∉ twoStepSet^[i] S := by
  cases i with
  | zero => simpa using hS0
  | succ i =>
    rw [iterate_succ_apply']
    exact zero_notMem_twoStepSet _

theorem neg_mem_iterate {S : Finset (ZMod p)} (hS : ∀ s ∈ S, -s ∈ S) (i : ℕ) :
    ∀ x ∈ twoStepSet^[i] S, -x ∈ twoStepSet^[i] S := by
  induction i with
  | zero => simpa using hS
  | succ i ih =>
    rw [iterate_succ_apply']
    exact neg_mem_twoStepSet ih

/-- `x` lies in `S` exactly when it lies in `insert 0 S` and is nonzero. -/
theorem mem_iff_of_zero_notMem {S : Finset (ZMod p)} (hS0 : (0 : ZMod p) ∉ S)
    (x : ZMod p) : x ∈ S ↔ x ∈ insert 0 S ∧ x ≠ 0 := by
  constructor
  · intro hx
    exact ⟨Finset.mem_insert_of_mem hx, fun h => hS0 (h ▸ hx)⟩
  · rintro ⟨hx, hx0⟩
    rcases Finset.mem_insert.1 hx with h | h
    · exact absurd h hx0
    · exact h

/-! ### Integer facts -/

theorem int_eq_zero_of_dvd {P x : ℤ} (hP : 0 < P) (h : P ∣ x) (h1 : -P < x)
    (h2 : x < P) : x = 0 := by
  obtain ⟨c, rfl⟩ := h
  have hc : c = 0 := by
    rcases lt_trichotomy c 0 with hc | hc | hc
    · nlinarith
    · exact hc
    · nlinarith
  simp [hc]

theorem int_eq_self_of_dvd {P x : ℤ} (hP : 0 < P) (h : P ∣ x) (h1 : 0 < x)
    (h2 : x < 2 * P) : x = P := by
  obtain ⟨c, rfl⟩ := h
  have hc1 : 0 < c := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hc2 : c < 2 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hc : c = 1 := by omega
  simp [hc]

/-- `j` lies in `[u + 1, 2u] ∪ [-2u, -u - 1]`. -/
def Far (u j : ℤ) : Prop :=
  (u < j ∧ j ≤ 2 * u) ∨ (-(2 * u) ≤ j ∧ j < -u)

theorem int_core_pos {P u τ : ℤ} (hu : 1 ≤ u) (hP : 4 * u + 3 ≤ P) (hτ1 : u < τ)
    (hτ2 : τ ≤ 2 * u)
    (h : ∀ m : ℤ, 1 ≤ m → m ≤ u → ∃ jm, Far u jm ∧ P ∣ m * τ - jm) :
    u = 1 ∨ (u = 2 ∧ 9 ≤ P ∧ P ≤ 12) := by
  by_cases hu1 : u = 1
  · exact Or.inl hu1
  right
  obtain ⟨j2, hj2, hd2⟩ := h 2 (by norm_num) (by omega)
  unfold Far at hj2
  have hp2 : 2 * τ - j2 = P :=
    int_eq_self_of_dvd (by omega) hd2 (by omega) (by omega)
  by_cases hu2 : u = 2
  · refine ⟨hu2, ?_, ?_⟩ <;> omega
  exfalso
  obtain ⟨j3, hj3, hd3⟩ := h 3 (by norm_num) (by omega)
  unfold Far at hj3
  have hd : P ∣ (3 * τ - P) - j3 := by
    have := dvd_sub hd3 (dvd_refl P)
    convert this using 1
    ring
  have h0 := int_eq_zero_of_dvd (by omega) hd (by omega) (by omega)
  omega

theorem int_core {P u j : ℤ} (hu : 1 ≤ u) (hP : 4 * u + 3 ≤ P) (hj : Far u j)
    (h : ∀ m : ℤ, 1 ≤ m → m ≤ u → ∃ jm, Far u jm ∧ P ∣ m * j - jm) :
    u = 1 ∨ (u = 2 ∧ 9 ≤ P ∧ P ≤ 12) := by
  rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
  · exact int_core_pos hu hP hj1 hj2 h
  · refine int_core_pos (τ := -j) hu hP (by omega) (by omega) ?_
    intro m hm1 hm2
    obtain ⟨jm, hjm, hd⟩ := h m hm1 hm2
    refine ⟨-jm, ?_, ?_⟩
    · unfold Far at hjm ⊢
      omega
    · have := dvd_neg.2 hd
      convert this using 1
      ring


theorem zmod_two_cases : ∀ a b : ZMod 2, a ≠ 0 → b = 0 ∨ b = a := by
  decide

theorem prime_eq_eleven {q : ℕ} (hq : q.Prime) (h9 : 9 ≤ q) (h12 : q ≤ 12) : q = 11 := by
  interval_cases q <;> first | rfl | norm_num at hq

/-! ### Shapes of a centred progression with its zero removed -/

theorem eq_pair_of_image {S : Finset (ZMod p)} (hS0 : (0 : ZMod p) ∉ S) {d : ZMod p}
    (hd : d ≠ 0) {u : ℕ} (hu : u = 1)
    (hA : insert 0 S = (Finset.Icc (-(u : ℤ)) u).image (fun j : ℤ => (j : ZMod p) * d)) :
    S = {d, -d} := by
  subst hu
  ext x
  rw [mem_iff_of_zero_notMem hS0, hA, Finset.mem_image]
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, ⟨hj1, hj2⟩, rfl⟩, hx0⟩
    have : j = -1 ∨ j = 0 ∨ j = 1 := by push_cast at hj1 hj2; omega
    rcases this with rfl | rfl | rfl <;> simp at hx0 ⊢
  · rintro (rfl | rfl)
    · exact ⟨⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩, hd⟩
    · exact ⟨⟨-1, ⟨by norm_num, by norm_num⟩, by simp⟩, neg_ne_zero.2 hd⟩

theorem eq_quad_of_image {S : Finset (ZMod p)} (hS0 : (0 : ZMod p) ∉ S) {d : ZMod p}
    (hd : d ≠ 0) (h2d : 2 * d ≠ 0) {u : ℕ} (hu : u = 2)
    (hA : insert 0 S = (Finset.Icc (-(u : ℤ)) u).image (fun j : ℤ => (j : ZMod p) * d)) :
    S = {d, -d, 2 * d, -(2 * d)} := by
  subst hu
  ext x
  rw [mem_iff_of_zero_notMem hS0, hA, Finset.mem_image]
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, ⟨hj1, hj2⟩, rfl⟩, hx0⟩
    have : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by push_cast at hj1 hj2; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp at hx0 ⊢
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩, hd⟩
    · exact ⟨⟨-1, ⟨by norm_num, by norm_num⟩, by simp⟩, neg_ne_zero.2 hd⟩
    · exact ⟨⟨2, ⟨by norm_num, by norm_num⟩, by simp⟩, h2d⟩
    · exact ⟨⟨-2, ⟨by norm_num, by norm_num⟩, by push_cast; ring⟩, neg_ne_zero.2 h2d⟩

/-- Every element of `D(S)` is `j • d` with `u < |j| ≤ 2u` when `S ∪ {0} = d • [-u, u]`. -/
theorem far_of_mem_twoStepSet {S : Finset (ZMod p)} {d : ZMod p} {u : ℕ}
    (hA : insert 0 S = (Finset.Icc (-(u : ℤ)) u).image (fun j : ℤ => (j : ZMod p) * d))
    {x : ZMod p} (hx : x ∈ twoStepSet S) : ∃ j : ℤ, Far u j ∧ x = (j : ZMod p) * d := by
  rw [twoStepSet, Finset.mem_sdiff] at hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_closedSumset.1 hx1
  rw [hA, Finset.mem_image] at ha hb
  obtain ⟨j1, hj1, rfl⟩ := ha
  obtain ⟨j2, hj2, rfl⟩ := hb
  rw [Finset.mem_Icc] at hj1 hj2
  refine ⟨j1 + j2, ?_, by push_cast; ring⟩
  by_contra hfar
  unfold Far at hfar
  apply hx2
  rw [hA, Finset.mem_image]
  exact ⟨j1 + j2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by push_cast; ring⟩

theorem intCast_ne_zero_of_lt {m : ℤ} (h1 : 0 < m) (h2 : m < p) : (m : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := int_eq_zero_of_dvd (by omega) h (by omega) h2
  omega


end PrimeOrbit
end OddMetamourPeriodsOfCirculantGraphsCycles
end

section
/-!
# Converse direction for every `n` and arithmetic helpers

Proves properties of the signed doubling order `μ(n)` and the converse direction
of `OddCirculant.classification` for every order `n ≥ 3`; the forward direction is
proved unconditionally later in this file via the self-contained Kneser and 2-atom
development.

-/

namespace OddMetamourPeriodsOfCirculantGraphsCycles

open SimpleGraph Function

/-! ## Facts about `μ(n)` -/

theorem one_mem_signedDoublingSet_three : 1 ∈ signedDoublingSet 3 :=
  ⟨by norm_num, Or.inr (by decide)⟩

theorem notMem_signedDoublingSet_two (j : ℕ) : j ∉ signedDoublingSet 2 := by
  rintro ⟨hj, h | h⟩
  · have h2 : (2 : ℤ) ∣ 2 ^ j := dvd_pow_self 2 hj.ne'
    have h3 := dvd_add (Int.ModEq.dvd h) h2
    norm_num at h3
  · have h2 : (2 : ℤ) ∣ 2 ^ j := dvd_pow_self 2 hj.ne'
    have h3 := dvd_add (Int.ModEq.dvd h) h2
    norm_num at h3

/-- If `μ(n) = k ≥ 3` with `n ≥ 3` odd or prime, then `n ≥ 5` (`μ(3) = 1`,
`μ(2)` does not exist). -/
theorem five_le_of_isLeast {n k : ℕ} (hn : 2 ≤ n) (hn4 : n ≠ 4)
    (hk : IsLeast (signedDoublingSet n) k) (hk3 : 3 ≤ k) : 5 ≤ n := by
  by_contra h
  interval_cases n
  · exact notMem_signedDoublingSet_two k hk.1
  · have := hk.2 one_mem_signedDoublingSet_three
    omega
  · exact hn4 rfl

theorem odd_of_prime_of_isLeast {p k : ℕ} (hp : p.Prime)
    (hk : IsLeast (signedDoublingSet p) k) : Odd p := by
  refine hp.odd_of_ne_two ?_
  rintro rfl
  exact notMem_signedDoublingSet_two k hk.1

/-- `μ(n) = k` gives `n ≤ 2 ^ k + 1`. -/
theorem le_of_mem_signedDoublingSet {n k : ℕ} (hk : k ∈ signedDoublingSet n) :
    n ≤ 2 ^ k + 1 := by
  obtain ⟨hk0, h | h⟩ := hk
  · have hd : (n : ℤ) ∣ 2 ^ k - 1 := by
      have := Int.ModEq.dvd h
      rw [← dvd_neg]
      simpa using this
    have hpos : (0 : ℤ) < 2 ^ k - 1 := by
      have : (2 : ℤ) ≤ 2 ^ k := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk0
      linarith
    have := Int.le_of_dvd hpos hd
    have hc : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; ring
    omega
  · have hd : (n : ℤ) ∣ 2 ^ k + 1 := by
      have := Int.ModEq.dvd h
      rw [← dvd_neg]
      have h' : -(2 ^ k + 1 : ℤ) = -1 - 2 ^ k := by ring
      rw [h']
      exact this
    have hpos : (0 : ℤ) < 2 ^ k + 1 := by positivity
    have := Int.le_of_dvd hpos hd
    have hc : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; ring
    omega

/-! ## Converse direction for every `n` -/

theorem odd_period_of_cycle_or_square_aux (n : ℕ) (hn : 3 ≤ n) (S : Finset (ZMod n))
    (k : ℕ)
    (hclass :
      ((∃ a : ZMod n, IsUnit a ∧ S = {a, -a}) ∧ Odd n ∧
          IsLeast (signedDoublingSet n) k ∧ Odd k ∧ 3 ≤ k) ∨
        (n = 11 ∧ (∃ c : ZMod n, IsUnit c ∧ S = {c, -c, 2 * c, -(2 * c)}) ∧ k = 5)) :
    minimalPeriod metamourGraph (circulantGraph (S : Set (ZMod n))) = k ∧
      Odd k ∧ 3 ≤ k := by
  rcases hclass with ⟨⟨a, ha, rfl⟩, hoddn, hl, hodd, hk3⟩ | ⟨rfl, ⟨c, hc, rfl⟩, rfl⟩
  · have hn5 : 5 ≤ n := five_le_of_isLeast (by omega)
      (by rintro rfl; exact absurd hoddn (by decide)) hl hk3
    have : Fact (1 < n) := ⟨by omega⟩
    have hc := pair_conn ha.ne_zero
    refine ⟨?_, hodd, hk3⟩
    rw [minimalPeriod_metamour_eq hc.1 hc.2]
    exact (isLeast_minimalPeriod_pair hn5 hoddn ha).unique hl
  · exact ⟨eleven_dilate_metamour hc, by decide, by norm_num⟩


end OddMetamourPeriodsOfCirculantGraphsCycles
end

section
/-!
# Propagation of sumset stabilizers

A closed state contains zero.  The next one consists of zero together
with the new points in the double sumset.  The only external input to
the propagation argument is Kneser's finite sumset inequality.
-/

open Finset
open scoped Pointwise

namespace OddCirculant

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def per (T : Finset G) : Finset G :=
  univ.filter fun a => ∀ x : G, x + a ∈ T ↔ x ∈ T

def Step (A : Finset G) : Finset G :=
  insert 0 ((A + A) \ A)


def Spans (A : Finset G) : Prop :=
  ∀ U : Finset G, A ⊆ U → U + U ⊆ U → U = univ

/-- Kneser's theorem for nonempty finite subsets of the ambient group. -/
def Kneser (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ A B : Finset G, A.Nonempty → B.Nonempty →
    #(A + per (A + B)) + #(B + per (A + B)) ≤ #(A + B) + #(per (A + B))

variable {A B C D F H J T X Y : Finset G} {a b x y z : G}

@[simp] theorem mem_per : a ∈ per T ↔ ∀ v : G, v + a ∈ T ↔ v ∈ T := by
  simp [per]

@[simp] theorem zero_per (T : Finset G) : (0 : G) ∈ per T := by
  simp

theorem per_add (ha : a ∈ per T) (hb : b ∈ per T) : a + b ∈ per T := by
  rw [mem_per] at ha hb ⊢
  intro v
  rw [← add_assoc, hb, ha]

theorem per_neg (ha : a ∈ per T) : -a ∈ per T := by
  rw [mem_per] at ha ⊢
  intro v
  simpa using (ha (v + -a)).symm

theorem absorb (ha : a ∈ A) (hb : b ∈ per A) : a + b ∈ A :=
  (mem_per.mp hb a).mpr ha

omit [Fintype G] in
theorem in_left (ha : a ∈ A) (hb : b ∈ B) : a + b ∈ A + B :=
  mem_add.mpr ⟨a, ha, b, hb, rfl⟩

omit [Fintype G] in
theorem grow (h : (0 : G) ∈ B) : A ⊆ A + B := by
  intro v hv
  simpa using in_left hv h

omit [Fintype G] in
theorem enlarge (h : A ⊆ B) (k : X ⊆ Y) : A + X ⊆ B + Y := by
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.mp hv
  exact in_left (h hu) (k hw)

theorem saturate (h : H ⊆ per T) : T + H ⊆ T := by
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.mp hv
  exact absorb hu (h hw)

theorem saturated (T : Finset G) : T + per T = T :=
  Subset.antisymm (saturate (by exact le_rfl)) (grow (zero_per T))

theorem period_subgroup (T : Finset G) : per T ⊆ per (per T) := by
  intro v hv
  rw [mem_per]
  intro u
  exact ⟨fun h => by simpa using per_add h (per_neg hv),
         fun h => per_add h hv⟩

theorem period_sum (h : H ⊆ per A) : H ⊆ per (A + B) := by
  intro v hv
  rw [mem_per]
  intro u
  constructor
  · intro hu
    obtain ⟨a, ha, b, hb, he⟩ := mem_add.mp hu
    refine mem_add.mpr ⟨a + -v, absorb ha (per_neg (h hv)), b, hb, ?_⟩
    rw [add_right_comm, he, add_neg_cancel_right]
  · intro hu
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hu
    rw [add_right_comm]
    exact in_left (absorb ha (h hv)) hb

theorem period_right (A T : Finset G) : per T ⊆ per (A + per T) := by
  rw [add_comm A]
  exact period_sum (period_subgroup T)

theorem period_union (h : H ⊆ per X) (k : H ⊆ per Y) :
    H ⊆ per (X ∪ Y) := by
  intro v hv
  rw [mem_per]
  intro u
  simp only [mem_union, mem_per.mp (h hv) u, mem_per.mp (k hv) u]

theorem period_diff (h : H ⊆ per X) (k : H ⊆ per Y) :
    H ⊆ per (X \ Y) := by
  intro v hv
  rw [mem_per]
  intro u
  simp only [mem_sdiff, mem_per.mp (h hv) u, mem_per.mp (k hv) u]

/-- A missing point of an invariant set forces its entire coset missing. -/
theorem coset_gap (h : H ⊆ per X) (k : X ⊆ Y) (hx : x ∉ X)
    (hy : ∀ v ∈ H, x + v ∈ Y) : #X + #H ≤ #Y := by
  have le : #H ≤ #(Y \ X) := by
    apply card_le_card_of_injOn (fun v => x + v)
    · intro v hv
      exact mem_sdiff.mpr ⟨hy v hv, fun he =>
        hx ((mem_per.mp (h hv) x).mp he)⟩
    · exact fun _ _ _ _ eq => add_left_cancel eq
  have hv := card_le_card k
  rw [card_sdiff_of_subset k] at le
  omega

theorem close_gap (h : H ⊆ per X) (h' : H ⊆ per Y)
    (k : X ⊆ Y) (small : #Y < #X + #H) : Y = X := by
  apply Subset.antisymm _ k
  intro v hv
  by_contra hn
  exact small.not_ge (coset_gap h k hn fun _ hw => absorb hv (h' hw))

omit [Fintype G] in
theorem sym_sum (s : Sym X) (t : Sym Y) : Sym (X + Y) := by
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.mp hv
  rw [neg_add]
  exact in_left (s _ hu) (t _ hw)

theorem sym_per (T : Finset G) : Sym (per T) := fun _ h => per_neg h

omit [Fintype G] in
theorem sym_diff (s : Sym X) (t : Sym Y) : Sym (X \ Y) := by
  intro v hv
  obtain ⟨hx, hy⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨s v hx, fun h => hy (by simpa using t _ h)⟩

omit [Fintype G] in
theorem sym_step (s : Sym A) : Sym (Step A) := by
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · simp [Step]
  · exact mem_insert_of_mem (sym_diff (sym_sum s s) s _ h)

omit [Fintype G] in
theorem shift_card (z : G) (A : Finset G) : #({z} + A : Finset G) = #A := by
  have eq : ({z} + A : Finset G) =
      A.map ⟨fun x => z + x, fun _ _ h => add_left_cancel h⟩ := by
    ext u
    simp [mem_add, mem_map]
    rfl
  rw [eq, card_map]

theorem involution_unique {Q : Type*} [AddCommGroup Q] [Fintype Q]
    [IsAddCyclic Q] {x y : Q} (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : x + x = 0) (ey : y + y = 0) : x = y := by
  classical
  by_contra hxy
  have sub : ({x, y, 0} : Finset Q) ⊆
      univ.filter (fun z : Q => (2 : ℕ) • z = 0) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [two_nsmul, ex, ey]
  have bound := (card_le_card sub).trans
    (IsAddCyclic.card_nsmul_eq_zero_le (by decide : 0 < (2 : ℕ)))
  simp [hx, hy, hxy] at bound


def periodGroup (T : Finset G) : AddSubgroup G where
  carrier := ↑(per T)
  zero_mem' := zero_per T
  add_mem' := fun ha hb => per_add ha hb
  neg_mem' := fun ha => per_neg ha

theorem nonzero_half [IsAddCyclic G] (hx : x ∉ per T) (hy : y ∉ per T)
    (ex : x + x ∈ per T) (ey : y + y ∈ per T) :
    ∃ v ∈ per T, x + v = y := by
  classical
  let H := periodGroup T
  let q := QuotientAddGroup.mk' H
  let : IsAddCyclic (G ⧸ H) :=
    isAddCyclic_of_surjective q (QuotientAddGroup.mk'_surjective H)
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hz (v : G) : q v = 0 ↔ v ∈ per T := by
    rw [← map_zero q, eq_comm]
    change QuotientAddGroup.mk' H 0 = QuotientAddGroup.mk' H v ↔ _
    rw [QuotientAddGroup.mk'_eq_mk']
    simp only [zero_add, exists_eq_right]
    rfl
  have eq : q x = q y := involution_unique
    (mt (hz x).mp hx) (mt (hz y).mp hy)
    (by rw [← map_add, hz]; exact ex)
    (by rw [← map_add, hz]; exact ey)
  exact (QuotientAddGroup.mk'_eq_mk' H).mp eq

omit [Fintype G] in
theorem shift_mem (x : G) (Y : Finset G) :
    z ∈ ({x} + Y : Finset G) ↔ ∃ y ∈ Y, x + y = z := by
  simp [mem_add]

theorem one_coset (hin : per T ⊆ per Y) (hy : y ∈ Y)
    (hs : #Y < #(per T) + #(per T)) : Y = {y} + per T := by
  apply close_gap (period_right _ _) hin
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := (shift_mem y _).mp hz
    exact absorb hy (hin hv)
  · rw [shift_card]
    exact hs

theorem reflected_coset (neg : -y ∈ ({y} + per T : Finset G)) :
    y + y ∈ per T := by
  obtain ⟨v, hv, he⟩ := (shift_mem y _).mp neg
  have eq : y + y = -v := by rw [eq_neg_iff_add_eq_zero, add_assoc, he, add_neg_cancel]
  rw [eq]
  exact per_neg hv

/-- A symmetric proper sumset with only one missing coset must omit
every point inducing a nonzero involution in its quotient. -/
theorem omit_involution [IsAddCyclic G] (s : Sym T)
    (ht : T ≠ univ) (h0 : (0 : G) ∈ T)
    (small : #(univ \ T) < #(per T) + #(per T))
    (hz : z ∉ per T) (hz2 : z + z ∈ per T) : z ∉ T := by
  have ny : (univ \ T).Nonempty := by
    by_contra he
    exact ht (Subset.antisymm (subset_univ _) (by
      intro a ha
      by_contra h
      exact he ⟨a, mem_sdiff.mpr ⟨ha, h⟩⟩))
  obtain ⟨y, hy⟩ := ny
  have hy' := (mem_sdiff.mp hy).2
  have notper : y ∉ per T := fun h => hy' (by simpa using absorb h0 h)
  have allp : per T ⊆ per (univ : Finset G) := by
    intro a _
    simp
  have eq := one_coset (period_diff allp (by exact le_rfl)) hy small
  have neg : -y ∈ ({y} + per T : Finset G) := by
    rw [← eq]
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => hy' (by simpa using s _ h)⟩
  obtain ⟨v, hv, rfl⟩ := nonzero_half notper hz (reflected_coset neg) hz2
  exact fun h => hy' ((mem_per.mp hv y).mp h)

end OddCirculant
end

section
/-!
# Extra cosets in the successor of a closed symmetric state

We use the inequality for C + X twice. An extra coset forces equality
of the two stabilizers. The uncovered part of X + H must then be
a single coset, of order two modulo H.
-/

open Finset
open scoped Pointwise
set_option autoImplicit false

namespace OddCirculant

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A C D F H T X Y : Finset G} {z : G}

theorem sym_union (s : Sym C) (t : Sym H) : Sym (C ∪ H) := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_union_left _ (s _ h)
  · exact mem_union_right _ (t _ h)

theorem shift_subset (hz : z ∈ X) (hc : C ⊆ Y) :
    ({z} + C : Finset G) ⊆ X + Y := by
  exact enlarge (singleton_subset_iff.mpr hz) hc

theorem outside_shift (sc : Sym C) (out : z ∉ C + D) :
    Disjoint D ({z} + C : Finset G) := by
  apply disjoint_left.mpr
  intro y hy h
  obtain ⟨c, hc, rfl⟩ := (shift_mem z _).mp h
  exact out (by simpa [add_comm z c] using in_left (sc c hc) hy)

variable [Fintype G]

omit [Fintype G] in
theorem grow_right (h : (0 : G) ∈ X) : Y ⊆ X + Y := by
  rw [add_comm]
  exact grow h

theorem period_lift (hp : per T ⊆ per F) (h : per T ⊆ per X)
    (small : #(X + per F) < #X + #(per T)) : X + per F = X :=
  close_gap h (hp.trans (period_right X F)) (grow (zero_per F)) small

theorem forced_period (kn : Kneser G) (nc : C.Nonempty) (nx : X.Nonempty)
    (cp : per T ⊆ per C) (dp : per T ⊆ per D)
    (dh : per T ⊆ D) (diff : D \ C = per T) (dx : D ⊆ X + per T)
    (small : #(C + X) < #C + #D + #(per T))
    (hz : z ∈ X) (extra : z ∉ D + per (C + X)) : per (C + X) = per T := by
  have hj : per T ⊆ per (C + X) := period_sum cp
  have dj : D + per (C + X) ⊆ X + per (C + X) := by
    have sub : D ⊆ X + per (C + X) := dx.trans (enlarge (by exact le_rfl) hj)
    exact (enlarge sub (by exact le_rfl)).trans (saturate (period_right _ _))
  have gap := coset_gap (period_right D (C + X)) dj extra
    (fun _ hv => in_left hz hv)
  have bound := kn C X nc nx
  have dl := card_le_card (grow (A := D) (zero_per (C + X)))
  have cl := card_le_card (grow (A := C) (zero_per (C + X)))
  have ce := period_lift hj cp (by omega)
  have de := period_lift hj dp (by omega)
  apply Subset.antisymm _ hj
  intro v hv
  have dv : v ∈ D := by
    have inc := in_left (dh (zero_per T)) hv
    rwa [zero_add, de] at inc
  rw [← diff]
  refine mem_sdiff.mpr ⟨dv, fun h => ?_⟩
  have zero : (0 : G) ∈ C := by
    have inc := in_left h (per_neg hv)
    rwa [add_neg_cancel, ce] at inc
  have zero' := zero_per T
  rw [← diff] at zero'
  exact (mem_sdiff.mp zero').2 zero

theorem extra_is_one_coset (kn : Kneser G) (nc : C.Nonempty)
    (dp : per T ⊆ per D) (dx : D ⊆ X + per T)
    (small : #(C + X) < #C + #D + #(per T))
    (hz : z ∈ X) (out : z ∉ D) (hp : per (C + X) = per T) :
    X + per T = D ∪ ({z} + per T : Finset G) := by
  have bound := kn C X nc ⟨_, hz⟩
  rw [hp] at bound
  have cl := card_le_card (grow (A := C) (zero_per T))
  have zx : z ∈ (X + per T) \ D :=
    mem_sdiff.mpr ⟨grow (zero_per T) hz, out⟩
  have eq := one_coset (period_diff (period_right X T) dp) zx (by
    rw [card_sdiff_of_subset dx]
    have hpos := card_pos.mpr (show (per T).Nonempty from ⟨_, zero_per T⟩)
    omega)
  rw [← eq]
  exact (union_sdiff_of_subset dx).symm

theorem extra_twice (sx : Sym X) (sd : Sym D)
    (hz : z ∈ X) (out : z ∉ D)
    (cover : X + per T = D ∪ ({z} + per T : Finset G)) : z + z ∈ per T := by
  have neg : -z ∈ X + per T := grow (zero_per T) (sx _ hz)
  rw [cover, mem_union] at neg
  exact reflected_coset (neg.resolve_left (fun h => out (by simpa using sd _ h)))

/-- With at most one extra coset, the sum with C catches all of 2X if it
contains a representative of the coset. -/
theorem catch_sum (cx : C ⊆ X) (inF : D ⊆ C + X)
    (dc : D = C ∪ per T) (hp : per (C + X) = per T)
    (cover : X + per T = D ∪ ({z} + per T : Finset G))
    (zz : z + z ∈ per T) (present : z ∈ C + X) :
    X + X = C + X := by
  have split (x : G) (hx : x ∈ X) : x ∈ D ∨ ∃ h ∈ per T, z + h = x := by
    have xh := grow (zero_per T) hx
    rwa [cover, mem_union, shift_mem] at xh
  have hold (x h : G) (hx : x ∈ C + X) (hh : h ∈ per T) : x + h ∈ C + X :=
    absorb hx (by rwa [hp])
  have fx : X ⊆ C + X := by
    intro x hx
    rcases split x hx with h | ⟨h, hh, rfl⟩
    · exact inF h
    · exact hold _ _ present hh
  have one (x y : G) (hx : x ∈ D) (hy : y ∈ X) : x + y ∈ C + X := by
    rw [dc, mem_union] at hx
    rcases hx with hx | hx
    · exact in_left hx hy
    · rw [add_comm x y]
      exact hold _ _ (fx hy) hx
  apply Subset.antisymm _ (enlarge cx (by exact le_rfl))
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hv
  rcases split x hx with h | ⟨a, ha, rfl⟩
  · exact one _ _ h hy
  rcases split y hy with h | ⟨b, hb, rfl⟩
  · rw [add_comm (z + a) y]
    exact one _ _ h hx
  · rw [add_add_add_comm]
    exact hold _ _ (inF (by rw [dc]; exact mem_union_right _ zz)) (per_add ha hb)

theorem no_present (kn : Kneser G) (cx : C ⊆ X) (inF : D ⊆ C + X)
    (dc : D = C ∪ per T) (hp : per (C + X) = per T)
    (dp : per T ⊆ per D) (dx : D ⊆ X + per T)
    (cover : X + per T = D ∪ ({z} + per T : Finset G))
    (hz : z ∈ X) (out : z ∉ D) (zz : z + z ∈ per T)
    (small : #(X + X) < #D + #D) : z ∉ C + X := by
  intro present
  have eq := catch_sum cx inF dc hp cover zz present
  have big := coset_gap dp dx out (fun _ hv => in_left hz hv)
  have bound := kn X X ⟨_, hz⟩ ⟨_, hz⟩
  rw [eq, hp] at bound
  rw [eq] at small
  omega

/-- A translate and its base form a closed set if the sum of the base
is already covered and the translating element doubles into a period. -/
theorem two_parts (zz : z + z ∈ per D)
    (dd : D + D ⊆ D ∪ ({z} + D : Finset G)) :
    (D ∪ ({z} + D : Finset G)) + (D ∪ ({z} + D : Finset G)) ⊆
      D ∪ ({z} + D : Finset G) := by
  have shift (x : G) (hx : x ∈ D ∪ ({z} + D : Finset G)) :
      z + x ∈ D ∪ ({z} + D : Finset G) := by
    rcases mem_union.mp hx with h | h
    · exact mem_union_right _ ((shift_mem _ _).mpr ⟨_, h, rfl⟩)
    obtain ⟨d, hd, rfl⟩ := (shift_mem _ _).mp h
    rw [← add_assoc, add_comm (z + z)]
    exact mem_union_left _ (absorb hd zz)
  have add (a b : G) (ha : a ∈ D) (hb : b ∈ D ∪ ({z} + D : Finset G)) :
      a + b ∈ D ∪ ({z} + D : Finset G) := by
    rcases mem_union.mp hb with h | h
    · exact dd (in_left ha h)
    obtain ⟨d, hd, rfl⟩ := (shift_mem _ _).mp h
    rw [add_left_comm]
    exact shift _ (dd (in_left ha hd))
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  rcases mem_union.mp ha with h | h
  · exact add _ _ h hb
  obtain ⟨d, hd, rfl⟩ := (shift_mem _ _).mp h
  rw [add_assoc]
  exact shift _ (add _ _ hd hb)

theorem bound_group (sX : Spans X) (sc : Sym C)
    (dh : per T ⊆ D) (cd : C ⊆ D) (dp : per T ⊆ per D)
    (cp : per T ⊆ per C) (inF : D ⊆ C + X) (dF : D + D ⊆ C + X)
    (cover : X + per T = D ∪ ({z} + per T : Finset G))
    (hz : z ∈ X) (zz : z + z ∈ per T) (out : z ∉ C + X)
    (small : #(C + X) < #C + #D + #(per T)) :
    #(univ : Finset G) ≤ #D + #D := by
  have apart : Disjoint D ({z} + C : Finset G) :=
    outside_shift sc (fun h => out (dF (enlarge cd (by exact le_rfl) h)))
  have trans : ({z} + C : Finset G) ⊆ C + X := by
    rw [add_comm C]
    exact shift_subset hz (by exact le_rfl)
  have zcp : per T ⊆ per ({z} + C : Finset G) := by
    rw [add_comm]
    exact period_sum cp
  have feq : C + X = D ∪ ({z} + C : Finset G) := by
    apply close_gap (period_union dp zcp) (period_sum cp) (union_subset inF trans)
    rw [card_union_of_disjoint apart, shift_card, add_comm (#D)]
    exact small
  have dd : D + D ⊆ D ∪ ({z} + D : Finset G) := by
    rw [feq] at dF
    exact dF.trans (union_subset_union (by exact le_rfl) (enlarge (by exact le_rfl) cd))
  have xu : X ⊆ D ∪ ({z} + D : Finset G) := by
    have sub := grow (A := X) (zero_per T)
    rw [cover] at sub
    exact sub.trans (union_subset_union (by exact le_rfl) (enlarge (by exact le_rfl) dh))
  have hall := sX _ xu (two_parts (dp zz) dd)
  rw [← hall]
  exact (card_union_le _ _).trans (by rw [shift_card])

theorem impossible_extra [IsAddCyclic G] (kn : Kneser G)
    (sX : Spans X) (sx : Sym X) (sc : Sym C) (st : Sym T)
    (t0 : (0 : G) ∈ T) (proper : T ≠ univ) (xt : X ⊆ T)
    (nc : C.Nonempty) (cx : C ⊆ X) (cp : per T ⊆ per C)
    (dc : D = C ∪ per T) (diff : D \ C = per T)
    (dx : D ⊆ X + per T) (inF : D ⊆ C + X) (dF : D + D ⊆ C + X)
    (small : #(X + X) < #C + #D + #(per T)) (dd : #D = #C + #(per T))
    (thin : #D + #D < #T + #(per T) + #(per T))
    (hz : z ∈ X) (extra : z ∉ D + per (C + X)) : False := by
  have dh : per T ⊆ D := by rw [dc]; exact subset_union_right
  have cd : C ⊆ D := by rw [dc]; exact subset_union_left
  have dp : per T ⊆ per D := by
    rw [dc]
    exact period_union cp (period_subgroup T)
  have sd : Sym D := by rw [dc]; exact sym_union sc (sym_per T)
  have out : z ∉ D := fun h => extra (grow (zero_per _) h)
  have smaller := lt_of_le_of_lt (card_le_card (enlarge cx (show X ⊆ X from le_rfl))) small
  have hp := forced_period kn nc ⟨_, hz⟩ cp dp dh diff dx smaller hz extra
  have cover := extra_is_one_coset kn nc dp dx smaller hz out hp
  have zz := extra_twice sx sd hz out cover
  have nf := no_present kn cx inF dc hp dp dx cover hz out zz (by omega)
  have bound := bound_group sX sc dh cd dp cp inF dF cover hz zz nf smaller
  have gap : #(univ \ T) < #(per T) + #(per T) := by
    rw [card_sdiff_of_subset (subset_univ _)]
    have pos := card_pos.mpr (show (per T).Nonempty from ⟨_, zero_per T⟩)
    omega
  exact omit_involution st proper t0 gap (fun h => out (dh h)) zz (xt hz)

end OddCirculant
end

section
/-!
# Finite Kneser bound via intersecting translates

Based on Matt DeVos, arXiv:1303.3539, with induction in a fixed group.
We first prove the weak bound. A smaller sumset permits the strong
bound by saturation, and a proper overlap with equal sumset needs only
the weak bound. Thus no quotient or aperiodicity assumption is needed.
-/

open Finset
open scoped Pointwise
set_option autoImplicit false
namespace OddCirculant.KneserProof
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A B S C X Y H I U D : Finset G} {a b x y z : G}

def Bound (X Y : Finset G) :=
  #X + #Y ≤ #(X+Y) + #(per (X+Y))

def Smaller (S : Finset G) :=
  ∀ P Q : Finset G, P.Nonempty → Q.Nonempty → #(P+Q) < #S →
    #(P + per (P+Q)) + #(Q + per (P+Q)) ≤ #(P+Q) + #(per (P+Q))

theorem strong_of_weak (X Y : Finset G) (nx : X.Nonempty) (ny : Y.Nonempty)
    (ind : ∀ P Q : Finset G, P.Nonempty → Q.Nonempty → #(P+Q) = #(X+Y) → Bound P Q) :
    #(X + per (X+Y)) + #(Y + per (X+Y)) ≤ #(X+Y) + #(per (X+Y)) := by
  let K := per (X+Y)
  have eq : X + K + (Y + K) = X + Y := by
    rw [← add_assoc, add_right_comm X, show X+Y+K = X+Y from saturated _, saturated]
  have h := ind (X+K) (Y+K) (nx.mono (grow (zero_per _))) (ny.mono (grow (zero_per _)))
    (by rw [eq])
  unfold Bound at h
  rw [eq] at h
  exact h

omit [Fintype G] in
theorem piece (hx : x ∈ ({a} + H : Finset G)) : x - a ∈ H := by
  obtain ⟨u,hu,rfl⟩ := (shift_mem _ _).mp hx
  simpa using hu

omit [Fintype G] in
theorem coset (hx : x - a ∈ H) : x ∈ ({a} + H : Finset G) :=
  (shift_mem _ _).mpr ⟨x-a, hx, by abel⟩

theorem fibre_eq (hx : x ∈ ({a} + per C : Finset G)) :
    ({x} + per C : Finset G) = {a} + per C := by
  refine eq_of_subset_of_card_le ?_ (by rw [shift_card, shift_card])
  intro v hv
  obtain ⟨u,hu,rfl⟩ := (shift_mem _ _).mp hv
  exact absorb hx (period_right {a} C hu)

theorem one_shift (a : G) (B : Finset G) : per ({a} + B : Finset G) = per B := by
  ext x
  rw [mem_per, mem_per]
  have inc (v : G) : a + v ∈ ({a} + B : Finset G) ↔ v ∈ B := by
    rw [shift_mem]
    simp
  constructor
  · intro h v
    simpa only [add_assoc, inc] using h (a+v)
  · intro h v
    obtain ⟨w,rfl⟩ : ∃ w, v = a+w := ⟨v-a, by abel⟩
    rw [add_assoc, inc, inc, h]

theorem overlap (na : A.Nonempty) (bad : ¬Bound A B) :
    ∃ t : G, (A ∩ ({t} + B : Finset G)).Nonempty ∧
      #(A ∩ ({t} + B : Finset G)) < #A := by
  obtain ⟨a,ha⟩ := na
  have lost : ∃ b ∈ B, ∃ y ∈ A, b+(y-a) ∉ B := by
    by_contra! h
    have sub : A ⊆ {a} + per (A+B) := by
      intro y hy
      apply coset
      rw [add_comm A]
      apply period_sum (B := A) (show per B ⊆ per B from by exact le_rfl)
      have yes : ({y-a}+B : Finset G) ⊆ B := by
        intro z hz
        obtain ⟨b,hb,rfl⟩ := (shift_mem _ _).mp hz
        rw [add_comm]
        exact h b hb y hy
      have eq := eq_of_subset_of_card_le yes (by rw [shift_card])
      apply mem_per.mpr
      intro b
      conv_lhs => rw [← eq]
      rw [shift_mem, add_comm b]
      simp
    have inc : ({a}+B : Finset G) ⊆ A+B := enlarge (singleton_subset_iff.mpr ha) (by exact le_rfl)
    have l := card_le_card sub
    have r := card_le_card inc
    rw [shift_card] at l r
    exact bad (by unfold Bound; omega)
  obtain ⟨b,hb,y,hy,no⟩ := lost
  refine ⟨a-b, ⟨a,mem_inter.mpr ⟨ha,(shift_mem _ _).mpr ⟨b,hb,by abel⟩⟩⟩,
    card_lt_card ⟨inter_subset_left, ?_⟩⟩
  intro all
  have d := piece (mem_inter.mp (all hy)).2
  exact no (by rw [show b + (y-a) = y-(a-b) by abel]; exact d)

theorem expand (dis : Disjoint C D) (s : D ⊆ {a} + per C) (nd : D.Nonempty) (small : #D < #(per C)) :
    per (C ∪ D) = per D ∧ per D ⊆ per C ∧ #(per D) < #(per C) := by
  obtain ⟨x,hx⟩ := nd
  have le : per D ⊆ per C := by
    intro v hv
    have both := s (absorb hx hv)
    rw [← fibre_eq (s hx)] at both
    simpa using piece both
  have lt : #(per D) < #(per C) := by
    have sub : ({x}+per D : Finset G) ⊆ D := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := (shift_mem _ _).mp hy
      exact absorb hx ht
    have l := card_le_card sub
    rw [shift_card] at l
    omega
  have fixed : C + per (C ∪ D) = C := by
    apply close_gap (show per C ⊆ per C from by exact le_rfl)
      (period_sum (by exact le_rfl)) (grow (zero_per _))
    have sub : C + per (C ∪ D) ⊆ C ∪ D :=
      (enlarge (subset_union_left : C ⊆ C ∪ D) (by exact le_rfl)).trans (saturate (by exact le_rfl))
    have h := (card_le_card sub).trans (card_union_le C D)
    omega
  have h := period_right C (C ∪ D)
  rw [fixed] at h
  have d : (C ∪ D) \ C = D := by
    ext v
    simp only [mem_sdiff, mem_union]
    have h' : v ∈ D → v ∉ C := fun hd hc => disjoint_left.mp dis hc hd
    tauto
  have p := period_diff (show per (C ∪ D) ⊆ per (C ∪ D) from by exact le_rfl) h
  rw [d] at p
  exact ⟨Subset.antisymm p (period_union le (by exact le_rfl)), le, lt⟩

/-- An invariant, proper part of a coset misses at least one full orbit. -/
theorem pack (sub : X ⊆ {a} + per C) (hv : z ∈ ({a+b} + per C : Finset G))
    (sby : Y ⊆ {b} + per C) (no : z ∉ X+Y)
    (sx : I ⊆ per X) (sy : I ⊆ per Y) (si : I ⊆ per C)
    (less : #X + #Y < #(per C)) :
    #X + #Y + #I ≤ #(per C) := by
  let P : Finset G := {a} + per C
  let T := Y.image fun y => z-y
  have part : T ⊆ P \ X := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    refine mem_sdiff.mpr ⟨coset ?_,fun h => no ?_⟩
    · rw [show z-y-a = (z-(a+b)) + -(y-b) by abel]
      exact per_add (piece hv) (per_neg (piece (sby hy)))
    · simpa using in_left h hy
  have sc : #T = #Y := card_image_of_injective _ (by
    intro u v eq
    change z-u = z-v at eq
    exact neg_injective (add_left_cancel (show z + -u = z + -v by simpa [sub_eq_add_neg] using eq)))
  have pc : #P = #(per C) := shift_card _ _
  have st : I ⊆ per T := by
    intro v hv'
    rw [mem_per]
    intro u
    constructor
    · intro hu
      obtain ⟨y,hy,eq⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨y+v,absorb hy (sy hv'),by
        rw [← sub_sub,eq,add_sub_cancel_right]⟩
    · intro hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨y + -v,absorb hy (per_neg (sy hv')),by abel⟩
  have pd : I ⊆ per (P \ X) := period_diff (si.trans (period_right _ _)) sx
  by_contra! bad
  have rest : #(P \ X) = #P - #X := card_sdiff_of_subset sub
  have eq := close_gap st pd part (by omega)
  have : #(P \ X) = #T := congrArg card eq
  omega

def Converges (e : ℕ) (S U C : Finset G) : Prop :=
  C.Nonempty ∧ C ⊆ S ∧ e + #(U + per C) ≤ #C + #(per C)

structure Minimal (e : ℕ) (S U C : Finset G) : Prop where
  good : Converges e S U C
  least : ∀ T : Finset G, Converges e S U T → #(per C) ≤ #(per T)
  small : Smaller S
  bad : #S + #(per S) < e + #U

variable {e : ℕ}

theorem downward (m : Minimal e S U C) (nx : X.Nonempty) (ny : Y.Nonempty)
    (sx : X ⊆ {a} + per C) (sy : Y ⊆ {b} + per C)
    (s : X+Y ⊆ S) (hz : z ∈ ({a+b}+per C : Finset G)) (no : z ∉ S) :
    per (X+Y) ⊆ per C ∧
    #(U + per C) + #(X + per (X+Y)) + #(Y + per (X+Y)) <
      #(U + per (X+Y)) + #(per C) ∧
    2 * (#X + #Y) + #(U + per C) < 2 * #(per C) + #U := by
  let D := X+Y
  have nd : D.Nonempty := by
    obtain ⟨x,hx⟩ := nx
    obtain ⟨y,hy⟩ := ny
    exact ⟨_,in_left hx hy⟩
  have cover : D ⊆ {a+b} + per C := by
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
    apply coset
    rw [show x+y-(a+b) = (x-a)+(y-b) by abel]
    exact per_add (piece (sx hx)) (piece (sy hy))
  obtain ⟨nc,sc,conv⟩ := m.good
  have dis : Disjoint C D := by
    apply disjoint_left.mpr
    intro v hc hd
    rw [← fibre_eq (cover hd)] at hz
    obtain ⟨w,hw,eq⟩ := (shift_mem _ _).mp hz
    exact no (sc (eq ▸ absorb hc hw))
  have strict : #D < #(per C) := by
    have ss : D ⊂ {a+b} + per C := ⟨cover,fun rev => no (s (rev hz))⟩
    simpa only [shift_card] using card_lt_card ss
  obtain ⟨eq,sub,lt⟩ := expand dis cover nd strict
  have cs : C ∪ D ⊆ S := union_subset sc s
  have cnt := card_union_of_disjoint dis
  have lim := card_le_card cs
  have sm : #D < #S := by
    have := card_pos.mpr nc
    omega
  have bound := m.small X Y nx ny sm
  change #(X+per D) + #(Y+per D) ≤ #D + #(per D) at bound
  have loss : #(C ∪ D) + #(per D) < e + #(U + per D) := by
    by_contra! rev
    rw [← eq] at rev
    have h := m.least _ ⟨nc.mono subset_union_left,cs,rev⟩
    rw [eq] at h
    exact lt.not_ge h
  have drop : #(U + per C) + #(X + per D) + #(Y + per D) <
      #(U + per D) + #(per C) := by omega
  refine ⟨sub,drop,?_⟩
  have incl : #(U + per D) ≤ #(U + per C) :=
    card_le_card (enlarge (by exact le_rfl) sub)
  have xx : X + per D ⊆ {a} + per C :=
    (enlarge sx sub).trans (saturate (period_right _ _))
  have yy : Y + per D ⊆ {b} + per C :=
    (enlarge sy sub).trans (saturate (period_right _ _))
  have miss : z ∉ X + per D + (Y + per D) := by
    rw [← add_assoc,add_right_comm X,show X+Y+per D = D from saturated D,saturated]
    exact fun h => no (s h)
  have gap := pack xx hz yy miss (period_right _ D) (period_right _ D) sub (by omega)
  have xg : #X ≤ #(X + per D) := card_le_card (grow (zero_per _))
  have yg : #Y ≤ #(Y + per D) := card_le_card (grow (zero_per _))
  have := m.bad
  omega

theorem section_card (fill : ({a} + per C : Finset G) ⊆ U + per C)
    (inside : I ⊆ per C)
    (drop : #(U + per C) + #X + #Y < #(U + I) + #(per C)) :
    ¬ ((U+I) ∩ ({a}+per C : Finset G) ⊆ X ∪ Y) := by
  intro l
  have inc : U+I ⊆ U+per C := enlarge (by exact le_rfl) inside
  have cnt := card_le_card (union_subset inc fill)
  have sum := card_union_add_card_inter (U+I) ({a}+per C : Finset G)
  rw [shift_card] at sum
  have less := (card_le_card l).trans (card_union_le X Y)
  omega

theorem trimmed (inside : I ⊆ per C)
    (hx : x ∈ A+I) (hp : x ∈ ({a}+per C : Finset G)) :
    x ∈ (A ∩ ({a}+per C : Finset G)) + I := by
  obtain ⟨y,hy,v,hv,rfl⟩ := mem_add.mp hx
  have h : y ∈ ({a}+per C : Finset G) := by
    simpa using absorb hp (period_right {a} C (per_neg (inside hv)))
  exact in_left (mem_inter.mpr ⟨hy,h⟩) hv

theorem opposite (ha : a ∈ A)
    (inside : I ⊆ per C)
    (drop : #((A ∪ B) + per C) + #((A ∩ ({a}+per C : Finset G)) + I)
      + #((B ∩ ({b}+per C : Finset G)) + I) <
      #((A ∪ B) + I) + #(per C)) :
    (B ∩ ({a}+per C : Finset G)).Nonempty ∧
    Disjoint ({a}+per C : Finset G) ({b}+per C) := by
  have fill : ({a}+per C : Finset G) ⊆ (A ∪ B)+per C :=
    enlarge (singleton_subset_iff.mpr (mem_union_left _ ha)) (by exact le_rfl)
  by_contra bad
  apply section_card fill inside drop
  intro x hx
  obtain ⟨hu,hp⟩ := mem_inter.mp hx
  obtain ⟨y,hy,v,hv,rfl⟩ := mem_add.mp hu
  rcases mem_union.mp hy with h | h
  · exact mem_union_left _ (trimmed inside (in_left h hv) hp)
  · have hs : y ∈ ({a}+per C : Finset G) := by
      simpa using absorb hp (period_right {a} C (per_neg (inside hv)))
    have same : ({a}+per C : Finset G) = {b}+per C := by
      by_contra diff
      apply bad
      refine ⟨⟨y,mem_inter.mpr ⟨h,hs⟩⟩,disjoint_left.mpr ?_⟩
      intro w w1 w2
      exact diff ((fibre_eq w1).symm.trans (fibre_eq w2))
    rw [same] at hs
    exact mem_union_right _ (in_left (mem_inter.mpr ⟨h,hs⟩) hv)

theorem both_sides (ha : a ∈ A) (hb : b ∈ B)
    (apart : Disjoint ({a}+per C : Finset G) ({b}+per C)) :
    2 * #(per C) + #(A ∪ B) ≤ #((A ∪ B) + per C) +
      #(A ∩ ({a}+per C : Finset G)) + #(B ∩ ({a}+per C : Finset G)) +
      #(A ∩ ({b}+per C : Finset G)) + #(B ∩ ({b}+per C : Finset G)) := by
  let U := A ∪ B
  let P : Finset G := {a}+per C
  let Q : Finset G := {b}+per C
  have p : P ⊆ U+per C :=
    enlarge (singleton_subset_iff.mpr (mem_union_left _ ha)) (by exact le_rfl)
  have q : Q ⊆ U+per C :=
    enlarge (singleton_subset_iff.mpr (mem_union_right _ hb)) (by exact le_rfl)
  have g : U ⊆ U+per C := grow (zero_per _)
  have cnt := card_le_card (union_subset g (union_subset p q))
  have eq := card_union_add_card_inter U (P ∪ Q)
  have two : #(P ∪ Q) = #(per C) + #(per C) := by
    rw [card_union_of_disjoint apart]
    exact congrArg₂ (· + ·) (shift_card _ _) (shift_card _ _)
  have split : U ∩ (P ∪ Q) ⊆ (A ∩ P ∪ B ∩ P) ∪ (A ∩ Q ∪ B ∩ Q) := by
    intro x hx
    simp only [U,mem_inter,mem_union] at hx ⊢
    tauto
  have cut := (card_le_card split).trans (card_union_le _ _)
  have h1 := card_union_le (A ∩ P) (B ∩ P)
  have h2 := card_union_le (A ∩ Q) (B ∩ Q)
  change 2 * #(per C) + #U ≤ #(U+per C) + #(A ∩ P) + #(B ∩ P) + #(A ∩ Q) + #(B ∩ Q)
  omega

theorem impossible (m : Minimal e (A+B) (A ∪ B) C) : False := by
  have missing : ∃ a ∈ A, ∃ b ∈ B, ∃ z ∈ ({a+b}+per C : Finset G), z ∉ A+B := by
    by_contra! full
    have eq : A+B+per C = A+B := by
      apply Subset.antisymm _ (grow (zero_per _))
      intro u hu
      obtain ⟨x,hx,v,hv,rfl⟩ := mem_add.mp hu
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      exact full a ha b hb _ ((shift_mem _ _).mpr ⟨v,hv,rfl⟩)
    have h := period_right (A+B) C
    rw [eq] at h
    have cnt := card_le_card h
    have sub := card_le_card m.good.2.1
    have conv := m.good.2.2
    have pre : #(A ∪ B) ≤ #((A ∪ B)+per C) := card_le_card (grow (zero_per _))
    have := m.bad
    omega
  obtain ⟨a,ha,b,hb,z,hz,no⟩ := missing
  let P : Finset G := {a}+per C
  let Q : Finset G := {b}+per C
  have na : (A ∩ P).Nonempty :=
    ⟨a,mem_inter.mpr ⟨ha,coset (by simp)⟩⟩
  have nb : (B ∩ Q).Nonempty :=
    ⟨b,mem_inter.mpr ⟨hb,coset (by simp)⟩⟩
  obtain ⟨sub,drop,h1⟩ := downward m na nb
    (inter_subset_right) (inter_subset_right)
    (enlarge inter_subset_left inter_subset_left) hz no
  obtain ⟨nb',apart⟩ := opposite ha sub drop
  have na' : (A ∩ Q).Nonempty := by
    refine (opposite (B := A) (b := a) hb sub ?_).1
    rw [union_comm B A,add_right_comm]
    exact drop
  rw [add_comm a b] at hz
  have h2 := (downward m na' nb' inter_subset_right inter_subset_right
    (enlarge inter_subset_left inter_subset_left) hz no).2.2
  have h := both_sides ha hb apart
  dsimp only [P, Q] at h1 h2
  omega

omit [Fintype G] in
theorem inner : (A ∩ B) + (A ∪ B) ⊆ A+B := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
  rcases mem_union.mp hy with h | h
  · rw [add_comm x y]
    exact in_left h (mem_inter.mp hx).2
  · exact in_left (mem_inter.mp hx).1 h

theorem reduce (bad : ¬Bound A B) (ne : (A ∩ B).Nonempty)
    (less : #(A ∩ B) < #A)
    (small : Smaller (A+B))
    (aux : ∀ P Q : Finset G, P.Nonempty → #(P+Q) = #(A+B) → #P < #A → Bound P Q) :
    False := by
  classical
  let E := A ∩ B
  let U := A ∪ B
  let S := A+B
  have tot : #A + #B = #U + #E := (card_union_add_card_inter A B).symm
  have be : #S + #(per S) < #E + #U := by
    rw [add_comm (#E),← tot]
    exact Nat.lt_of_not_ge bad
  have sub : E+U ⊆ S := inner
  have lt : #(E+U) < #S := by
    by_contra! rev
    have eq := eq_of_subset_of_card_le sub rev
    have b := aux E U ne (congrArg card eq) less
    unfold Bound at b
    rw [eq] at b
    exact be.not_ge b
  obtain ⟨x,hx⟩ := ne
  have ux : x ∈ U := mem_union_left _ (mem_inter.mp hx).1
  have good : Converges (#E) S U (E+U) := by
    refine ⟨⟨_,in_left hx ux⟩,sub,?_⟩
    have b := small E U ⟨x,hx⟩ ⟨x,ux⟩ lt
    have g : #E ≤ #(E+per (E+U)) := card_le_card (grow (zero_per _))
    omega
  let coll := S.powerset.filter (Converges (#E) S U)
  have meet (T : Finset G) (h : Converges (#E) S U T) : T ∈ coll :=
    mem_filter.mpr ⟨mem_powerset.mpr h.2.1,h⟩
  obtain ⟨C,hc,least⟩ := exists_min_image coll (fun T => #(per T)) ⟨_,meet _ good⟩
  exact impossible (C := C) (e := #E) (A := A) (B := B)
    ⟨(mem_filter.mp hc).2,fun T h => least T (meet T h),small,be⟩

theorem weak (n : ℕ) :
    ∀ A B : Finset G, A.Nonempty → #(A+B) = n → Bound A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have sm (S : Finset G) (eq : #S = n) : Smaller S := by
      intro P Q np nq lt
      rw [eq] at lt
      apply strong_of_weak P Q np nq
      intro X Y nx _ ex
      exact ih _ lt X Y nx ex
    suffices go : ∀ m : ℕ, ∀ A B : Finset G, A.Nonempty →
        #(A+B) = n → #A = m → Bound A B by
      exact fun A B na eq => go _ A B na eq rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih' =>
      intro A B na eq en
      by_contra bad
      obtain ⟨t,ne,less⟩ := overlap na bad
      have move : A + ({t}+B : Finset G) = {t} + (A+B) := by
        rw [add_left_comm]
      have count : #(A + ({t}+B : Finset G)) = n := by
        rw [move,shift_card,eq]
      have nope : ¬Bound A ({t}+B) := by
        unfold Bound
        rw [move,one_shift,shift_card,shift_card]
        exact bad
      apply reduce nope ne less (sm _ count)
      intro P Q np sz lt
      rw [en] at lt
      exact ih' _ lt P Q np (sz.trans count) rfl

end OddCirculant.KneserProof

namespace OddCirculant

theorem kneser (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Kneser G := by
  intro X Y nx ny
  apply KneserProof.strong_of_weak X Y nx ny
  exact fun P Q np _ eq => KneserProof.weak _ P Q np eq

end OddCirculant

end

section
/-!
# Propagation along the distance-two operation

For a closed state A write K(A) for the size of the saturation by the
stabilizer H of A + A. When both successive sumsets have size less than
twice K(A), the successor stabilizer contains H and K cannot decrease.
-/

open Finset
open scoped Pointwise
set_option autoImplicit false

namespace OddCirculant

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A C D T F X : Finset G}

theorem step_zero (A : Finset G) : (0 : G) ∈ Step A := mem_insert_self _ _

theorem step_sum (h : (0 : G) ∈ A) : Step A ⊆ A + A := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact grow h h
  · exact (mem_sdiff.mp hx).1

theorem step_count (h : (0 : G) ∈ A) : #(A + A) + 1 = #A + #(Step A) := by
  have sub : A ⊆ A + A := grow h
  have pos := card_le_card sub
  have miss : (0 : G) ∉ (A + A) \ A := fun q => (mem_sdiff.mp q).2 h
  rw [Step, card_insert_of_notMem miss, card_sdiff_of_subset sub]
  omega

variable [Fintype G]

def H (A : Finset G) := per (A + A)

def K (A : Finset G) := #(A + H A)

theorem period_lt (ha : (0 : G) ∈ A) (gen : Spans A)
    (proper : A + A ≠ univ) : #(H A) < K A := by
  have sub : H A ⊆ A + H A := grow_right ha
  by_contra! h
  have eq := eq_of_subset_of_card_le sub h
  have inH : A ⊆ H A := by rw [eq]; exact grow (zero_per _)
  have all : H A = univ := gen _ inH (saturate (period_subgroup _))
  apply proper
  apply Subset.antisymm (subset_univ _)
  rw [← all]
  intro x hx
  simpa using absorb (grow ha ha) hx

theorem basal_sum (sc : Sym C) (nc : C.Nonempty) (cp : per T ⊆ per C)
    (hx : (0 : G) ∈ X) (cx : C ⊆ X) (dc : D = C ∪ per T) :
    D ⊆ C + X ∧ D + D ⊆ C + X := by
  have cf : C ⊆ C + X := grow hx
  have hf : per T ⊆ C + X := by
    obtain ⟨c, hc⟩ := nc
    have h0 : (0 : G) ∈ C + X := by simpa using in_left hc (cx (sc c hc))
    intro a ha
    simpa using absorb h0 (period_sum (B := X) cp ha)
  have df : D ⊆ C + X := by rw [dc]; exact union_subset cf hf
  refine ⟨df, ?_⟩
  intro t ht
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_add.mp ht
  have fp : per T ⊆ per (C + X) := period_sum cp
  have xf := df hx'
  have yf := df hy'
  rw [dc, mem_union] at hx' hy'
  rcases hx' with h | h
  · rcases hy' with k | k
    · exact in_left h (cx k)
    · exact absorb xf (fp k)
  · rw [add_comm x y]
    exact absorb yf (fp h)

theorem no_extra_sum (cx : C ⊆ X) (df : D + D ⊆ C + X)
    (noextra : X ⊆ D + per (C + X)) : X + X = C + X := by
  apply Subset.antisymm _ (enlarge cx (by exact le_rfl))
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hv
  obtain ⟨a, ha, h, hh, rfl⟩ := mem_add.mp (noextra hx)
  obtain ⟨b, hb, k, hk, rfl⟩ := mem_add.mp (noextra hy)
  rw [add_add_add_comm]
  exact absorb (df (in_left ha hb)) (per_add hh hk)

theorem propagate [IsAddCyclic G] (kn : Kneser G)
    (ha : (0 : G) ∈ A) (sa : Sym A) (gen : Spans A)
    (proper : A + A ≠ univ) (genX : Spans (Step A))
    (first : #(A + A) < K A + K A)
    (second : #(Step A + Step A) < K A + K A) :
    H A ⊆ H (Step A) ∧ K A ≤ K (Step A) := by
  let T := A + A
  let X := Step A
  let C := T \ (A + per T)
  let D := C ∪ per T
  have ht : (0 : G) ∈ T := grow ha ha
  have ap : A ⊆ A + per T := grow (zero_per T)
  have at' : A + per T ⊆ T :=
    (enlarge (show A ⊆ T from grow ha) (by exact le_rfl)).trans (saturate (by exact le_rfl))
  have hle : per T ⊆ A + per T := grow_right ha
  have sT : Sym T := sym_sum sa sa
  have sc : Sym C := sym_diff sT (sym_sum sa (sym_per T))
  have cp : per T ⊆ per C := period_diff (by exact le_rfl) (period_right A T)
  have cx : C ⊆ X := by
    intro v hv
    obtain ⟨tv, nv⟩ := mem_sdiff.mp hv
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨tv, fun h => nv (ap h)⟩)
  have hX : (0 : G) ∈ X := step_zero A
  have dx : D ⊆ X + per T :=
    union_subset (cx.trans (grow (zero_per T))) (grow_right hX)
  have dis : Disjoint C (per T) := by
    exact disjoint_left.mpr fun _ hv hh => (mem_sdiff.mp hv).2 (hle hh)
  have diff : D \ C = per T := by
    ext v
    rw [mem_sdiff, show D = C ∪ per T from rfl, mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h =>
      ⟨Or.inr h, fun c => disjoint_left.mp dis c h⟩⟩
  have dd : #D = #C + #(per T) := card_union_of_disjoint dis
  have tc : #T = K A + #C := by
    have le : K A ≤ #T := card_le_card at'
    have sub : #C = #T - K A := card_sdiff_of_subset at'
    omega
  have b : K A + K A ≤ #T + #(per T) := kn A A ⟨_, ha⟩ ⟨_, ha⟩
  have hh : #(per T) < K A := period_lt ha gen proper
  have nc : C.Nonempty := card_pos.mp (by omega)
  have kd : K A ≤ #D := by omega
  obtain ⟨inF, dF⟩ := basal_sum (D := D) sc nc cp hX cx rfl
  have noextra : X ⊆ D + per (C + X) := by
    intro z hz
    by_contra extra
    change #T < K A + K A at first
    change #(X + X) < K A + K A at second
    exact impossible_extra (C := C) (X := X) (T := T) (D := D)
      kn genX (sym_step sa) sc sT ht proper (step_sum ha)
      nc cx cp rfl diff dx inF dF (by omega) dd (by omega) hz extra
  have eq := no_extra_sum cx dF noextra
  have hj : per T ⊆ per (X + X) := by rw [eq]; exact period_sum cp
  exact ⟨hj, kd.trans (card_le_card (dx.trans (enlarge (by exact le_rfl) hj)))⟩

end OddCirculant


/-!
# Rigidity along an odd orbit

A nonzero common period would toggle its membership an odd number of
times. Starting at a largest closed state, propagation gives the required
common period for the entire forward orbit of each time.
-/

open Finset
open scoped Pointwise
set_option autoImplicit false

namespace OddCirculant

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A E X : Finset G} {z : G} {a : ℕ → Finset G} {n : ℕ}

theorem switch (nz : z ≠ 0) (inSum : z ∈ A + A) :
    z ∈ Step A ↔ z ∉ A := by
  simp [Step, nz, inSum]

variable [Fintype G]

theorem full_twice (he : (0 : G) ∈ E) (prev : Step E = A)
    (full : A + A = univ) : Step (Step A) = A := by
  have h0 : (0 : G) ∈ A := prev ▸ step_zero E
  have cover (x : G) (hx : x ∉ A) : x ∈ Step A :=
    mem_insert_of_mem (mem_sdiff.mpr ⟨full.symm ▸ mem_univ x, hx⟩)
  have sub : E ⊆ Step A := by
    intro x hx
    by_cases hz : x = 0
    · exact hz.symm ▸ step_zero A
    apply cover x
    rw [← prev]
    exact fun h => (switch hz (grow he hx)).mp h hx
  have ax : A ⊆ Step A + Step A := by
    exact (show A ⊆ E + E by rw [← prev]; exact step_sum he).trans (enlarge sub sub)
  ext x
  by_cases hz : x = 0
  · subst x
    exact iff_of_true (step_zero _) h0
  have all : x ∈ Step A + Step A := by
    by_cases h : x ∈ A
    · exact ax h
    · exact grow (step_zero A) (cover x h)
  rw [switch hz all, switch hz (by rw [full]; exact mem_univ _), not_not]

theorem proper_orbit (cycle : ∀ i, a (i + n) = a i)
    (next : ∀ i, a (i + 1) = Step (a i)) (hn : 0 < n)
    (h0 : ∀ i, (0 : G) ∈ a i) (long : ∀ i, a (i + 2) ≠ a i) (i : ℕ) :
    a i + a i ≠ univ := by
  intro full
  have prev : Step (a (i + n - 1)) = a i := by
    rw [← next, Nat.sub_add_cancel (by omega), cycle]
  apply long i
  rw [show i + 2 = i + 1 + 1 by omega, next, next]
  exact full_twice (h0 _) prev full

theorem orbit_spans (cycle : ∀ i, a (i + n) = a i)
    (next : ∀ i, a (i + 1) = Step (a i)) (hn : 0 < n)
    (h0 : ∀ i, (0 : G) ∈ a i) (gen : Spans (a 0)) (i : ℕ) : Spans (a i) := by
  intro U hu closed
  have later (k : ℕ) : a (i + k) ⊆ U := by
    induction k with
    | zero => exact hu
    | succ k ih =>
        rw [← Nat.add_assoc, next]
        exact (step_sum (h0 _)).trans ((enlarge ih ih).trans closed)
  have lap (j : ℕ) : a (j * n) = a 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, cycle, ih]
  have big : i ≤ i * n := Nat.le_mul_of_pos_right _ hn
  have h := later (i * n - i)
  rw [Nat.add_sub_of_le big, lap] at h
  exact gen U h closed

omit [Fintype G] in
theorem odd_switch (hn : Odd n) (cycle : ∀ i, a (i + n) = a i)
    (next : ∀ i, a (i + 1) = Step (a i)) (i : ℕ)
    (common : ∀ k, z ∈ a (i + k) + a (i + k)) : z = 0 := by
  by_contra nz
  have flip (k : ℕ) : z ∈ a (i + (k + 1)) ↔ z ∉ a (i + k) := by
    rw [← Nat.add_assoc, next, switch nz (common k)]
  have even (j : ℕ) : z ∈ a (i + (2 * j)) ↔ z ∈ a i := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show 2 * j.succ = (2 * j + 1) + 1 by omega, flip, flip, not_not, ih]
  obtain ⟨j, rfl⟩ := hn
  have bad := flip (2 * j)
  rw [cycle, even] at bad
  exact iff_not_self bad

theorem saturated_size (kn : Kneser G) [IsAddCyclic G]
    (next : ∀ i, a (i + 1) = Step (a i))
    (h0 : ∀ i, (0 : G) ∈ a i) (sym : ∀ i, Sym (a i))
    (gen : ∀ i, Spans (a i)) (proper : ∀ i, a i + a i ≠ univ)
    (largest : ∀ i, #(a i) ≤ #(a 0)) :
    (∀ i, #(a 0) ≤ K (a i)) ∧ Monotone (fun i => H (a i)) := by
  have size (i : ℕ) : #(a i + a i) < #(a 0) + #(a 0) := by
    have count := step_count (h0 i)
    rw [← next] at count
    have m := largest i
    have t := largest (i + 1)
    omega
  have advance (i : ℕ) (h : #(a 0) ≤ K (a i)) :
      H (a i) ⊆ H (a (i+1)) ∧ K (a i) ≤ K (a (i+1)) := by
    have first := size i
    have second := size (i + 1)
    have genX := gen (i+1)
    rw [next] at second genX ⊢
    exact propagate kn (h0 i) (sym i) (gen i) (proper i) genX (by omega) (by omega)
  have big (i : ℕ) : #(a 0) ≤ K (a i) := by
    induction i with
    | zero => exact card_le_card (grow (zero_per _))
    | succ i ih => exact ih.trans (advance i ih).2
  exact ⟨big, monotone_nat_of_le_succ (fun i => (advance i (big i)).1)⟩

/-- On an odd orbit of length greater than two every double sumset is
aperiodic, all states have the same size and all are critical pairs. -/
theorem rigidity [IsAddCyclic G] (kn : Kneser G) (hn : Odd n)
    (cycle : ∀ i, a (i + n) = a i)
    (next : ∀ i, a (i + 1) = Step (a i))
    (long : ∀ i, a (i + 2) ≠ a i)
    (closed : (0 : G) ∈ a 0) (sa : Sym (a 0)) (gen : Spans (a 0))
    (largest : ∀ i, #(a i) ≤ #(a 0)) (i : ℕ) :
    per (a i + a i) = {0} ∧ #(a i) = #(a 0) ∧
      #(a i + a i) + 1 = #(a i) + #(a i) := by
  have h0 (j : ℕ) : (0 : G) ∈ a j := by
    cases j with
    | zero => exact closed
    | succ j => rw [next]; exact step_zero _
  have sym (j : ℕ) : Sym (a j) := by
    induction j with
    | zero => exact sa
    | succ j ih => rw [next]; exact sym_step ih
  have pos : 0 < n := by obtain ⟨k, e⟩ := hn; omega
  have proper := proper_orbit cycle next pos h0 long
  have spans := orbit_spans cycle next pos h0 gen
  obtain ⟨big, mono⟩ := saturated_size kn next h0 sym spans proper largest
  have trivial (j : ℕ) : H (a j) = {0} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (zero_per _))
    intro z hz
    apply mem_singleton.mpr
    apply odd_switch hn cycle next j
    intro k
    have sub : H (a j) ⊆ H (a (j+k)) := mono (by omega : j ≤ j+k)
    have inSum : (0 : G) ∈ a (j+k) + a (j+k) := grow (h0 _) (h0 _)
    simpa using absorb inSum (sub hz)
  have eq (j : ℕ) : #(a j) = #(a 0) := by
    have bound := big j
    rw [K, trivial] at bound
    exact le_antisymm (largest j) (by simpa using bound)
  refine ⟨trivial i, eq i, ?_⟩
  rw [step_count (h0 i), ← next, eq i, eq (i+1)]

end OddCirculant


/-!
# Eliminating the non-elementary case in a critical self-pair

A decomposition with one partial coset would impose a permanent nonzero
point in the double sumsets. All arguments here are internal to the
finite group.
-/

open Finset
open scoped Pointwise
set_option autoImplicit false

namespace OddCirculant

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A L T : Finset G} {x y : G}

/-- The coset based at x is fully included in A. -/
def Full (A L : Finset G) (x : G) := ∀ h ∈ L, x + h ∈ A

/-- At most one meeting coset is partial. -/
def Quasi (A L : Finset G) :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ Full A L x → ¬ Full A L y → x - y ∈ L

def UniformOff (A L : Finset G) :=
  ∀ x ∈ A, x ∉ L → Full A L x

omit [DecidableEq G] in
theorem full_neg (sa : Sym A) (sl : Sym L) (full : Full A L (-x)) :
    Full A L x := by
  intro h hh
  simpa [add_comm h x] using sa _ (full _ (sl h hh))

theorem full_left (h : Full A L x) (hy : y ∈ A) : Full (A + A) L (x + y) := by
  intro v hv
  rw [add_right_comm]
  exact in_left (h _ hv) hy

omit [DecidableEq G] in
theorem quasi_pairs (sa : Sym A) (sl : Sym L) (quasi : Quasi A L)
    (hx : x ∈ A) (hy : y ∈ A) (px : ¬ Full A L x) (py : ¬ Full A L y) :
    x + y ∈ L := by
  simpa using quasi x hx (-y) (sa y hy) px (fun h => py (full_neg sa sl h))

theorem spreads_period [Fintype G] (sl : Sym L)
    (h : ∀ x ∈ T, Full T L x) : L ⊆ per T := by
  intro v hv
  rw [mem_per]
  intro x
  refine ⟨fun k => ?_, fun k => h x k v hv⟩
  simpa using h _ k _ (sl _ hv)

theorem quasi_uniform [Fintype G] (sa : Sym A) (ha : (0 : G) ∈ A)
    (sl : Sym L) (add : L + L ⊆ L) (nz : ∃ h ∈ L, h ≠ 0)
    (quasi : Quasi A L) (ap : per (A + A) = {0}) : UniformOff A L := by
  intro x hx outside
  by_contra bad
  have whole : Full A L 0 := by
    by_contra miss
    exact outside (by simpa using quasi x hx 0 ha bad miss)
  have sub : L ⊆ A := by
    intro a h
    simpa using whole a h
  have perL : L ⊆ per (A + A) := by
    apply spreads_period sl
    intro v hv
    obtain ⟨a, h, b, k, rfl⟩ := mem_add.mp hv
    by_cases fa : Full A L a
    · exact full_left fa k
    by_cases fb : Full A L b
    · rw [add_comm a b]
      exact full_left fb h
    have sum := quasi_pairs sa sl quasi h k fa fb
    intro w hw
    exact grow ha (sub (add (in_left sum hw)))
  obtain ⟨h, hh, hn⟩ := nz
  exact hn (mem_singleton.mp (ap ▸ perL hh))

theorem uniform_sum (add : L + L ⊆ L) (unif : UniformOff A L) :
    UniformOff (A + A) L := by
  intro x hx out
  obtain ⟨a, h, b, k, rfl⟩ := mem_add.mp hx
  by_cases left : a ∈ L
  · have right : b ∉ L := fun e => out (add (in_left left e))
    rw [add_comm a b]
    exact full_left (unif b k right) h
  · exact full_left (unif a h left) k

theorem uniform_step (zero : (0 : G) ∈ L) (sl : Sym L)
    (add : L + L ⊆ L) (unif : UniformOff A L) : UniformOff (Step A) L := by
  intro x hx outside h hh
  rcases mem_insert.mp hx with rfl | ht
  · exact (outside zero).elim
  obtain ⟨hs, ha⟩ := mem_sdiff.mp ht
  have out : x + h ∉ L := by
    intro hx'
    exact outside (by simpa using add (in_left hx' (sl h hh)))
  refine mem_insert_of_mem (mem_sdiff.mpr ⟨uniform_sum add unif x hs outside h hh, ?_⟩)
  intro hit
  exact ha (by simpa using unif _ hit out _ (sl h hh))

theorem uniform_covers [Fintype G] (sa : Sym A) (gen : Spans A)
    (add : L + L ⊆ L) (proper : L ≠ univ) (unif : UniformOff A L) :
    L ⊆ A + A := by
  have outside : ∃ x ∈ A, x ∉ L := by
    by_contra! h
    exact proper (gen L (fun {x} hx => h x hx) add)
  obtain ⟨a, h, out⟩ := outside
  intro b hb
  simpa using in_left (sa _ h) (unif a h out b hb)

end OddCirculant

namespace OddCirculant

open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {a : ℕ → Finset G} {n : ℕ} {A L : Finset G}

theorem exclude_quasi (hn : Odd n) (cycle : ∀ i, a (i + n) = a i)
    (next : ∀ i, a (i + 1) = Step (a i)) (i : ℕ)
    (sym : ∀ j, Sym (a j)) (spans : ∀ j, Spans (a j))
    (closed : (0 : G) ∈ a i) (ap : per (a i + a i) = {0})
    (hl : (0 : G) ∈ L) (sl : Sym L) (add : L + L ⊆ L)
    (proper : L ≠ univ) (nz : ∃ h ∈ L, h ≠ 0) : ¬ Quasi (a i) L := by
  intro q
  have holds (k : ℕ) : UniformOff (a (i + k)) L := by
    induction k with
    | zero => exact quasi_uniform (sym i) closed sl add nz q ap
    | succ k ih =>
      rw [← Nat.add_assoc, next]
      exact uniform_step hl sl add ih
  obtain ⟨h, hh, ne⟩ := nz
  exact ne (odd_switch hn cycle next i fun k =>
    uniform_covers (sym _) (spans _) add proper (holds k) hh)

theorem more_than_one_hole [IsAddCyclic G] (hn : Odd n)
    (cycle : ∀ i, a (i + n) = a i) (next : ∀ i, a (i + 1) = Step (a i))
    (sym : ∀ j, Sym (a j)) (size : 3 ≤ #(univ : Finset G))
    (eq : ∀ j, #(a j + a j) + 1 = #(a 0) + #(a 0)) :
    #(a 0) + #(a 0) < #(univ : Finset G) := by
  by_contra! le
  have many : ¬ ∀ z : G, (2 : ℕ) • z = 0 := by
    intro h
    have b := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (by decide : 0 < (2 : ℕ))
    simp only [h, filter_true] at b
    omega
  obtain ⟨z, hz⟩ := not_forall.mp many
  apply hz
  have z0 : z = 0 := by
    apply odd_switch hn cycle next 0
    intro k
    let T := a (0+k) + a (0+k)
    change z ∈ T
    by_contra no
    have c : #(univ \ T) ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _)]
      have et : #T + 1 = #(a 0) + #(a 0) := eq _
      omega
    have no' : -z ∉ T := by
      intro h
      exact no (by simpa only [neg_neg] using sym_sum (sym _) (sym _) _ h)
    have neg : -z = z := card_le_one.mp c _ (mem_sdiff.mpr ⟨mem_univ _, no'⟩)
      _ (mem_sdiff.mpr ⟨mem_univ _, no⟩)
    exact hz (by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.mp neg)
  simp [z0]

end OddCirculant

namespace OddCirculant

open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {a : ℕ → Finset G} {n : ℕ} {A L : Finset G}

/-- An arithmetic progression of length equal to the cardinality. -/
def Progression (A : Finset G) : Prop :=
  ∃ b d : G, ∀ x, x ∈ A ↔ ∃ j : ℕ, j < #A ∧ b + j • d = x

omit [Fintype G] in
theorem quasi_from_coset (sl : Sym L) (add : L + L ⊆ L)
    {b : G} (focus : ∀ x ∈ A, x - b ∉ L → Full A L x) : Quasi A L := by
  intro x hx y hy px py
  have xl : x - b ∈ L := by by_contra h; exact px (focus x hx h)
  have yl : y - b ∈ L := by by_contra h; exact py (focus y hy h)
  have inc := add (in_left xl (sl _ yl))
  rwa [← sub_eq_add_neg, sub_sub_sub_cancel_right] at inc

end OddCirculant
end

section
/-!
# Two-atoms for the symmetric self-pair
The method follows Hamidoune, Some additive applications of the
isoperimetric approach, §8.  Only the boundary bound |S|-1 is needed.
-/

open Finset
open scoped Pointwise
set_option autoImplicit false

namespace OddCirculant.Atoms

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {S X Y T U A L I : Finset G} {x y z a b t : G}

def Admit (S X : Finset G) : Prop :=
  2 ≤ #X ∧ #(X+S) + 2 ≤ #(univ : Finset G)

structure Atom (S X : Finset G) : Prop where
  ok : Admit S X
  bound : ∀ Y : Finset G, Admit S Y → #(X+S) + #Y ≤ #(Y+S) + #X
  tiny : ∀ Y : Finset G, Admit S Y → #(Y+S) + #X ≤ #(X+S) + #Y → #X ≤ #Y

omit [Fintype G] in
theorem shift_sum (S X : Finset G) (x : G) :
    #(({x}+X : Finset G)+S) = #(X+S) := by rw [add_assoc,shift_card]

theorem translate (h : Atom S X) (x : G) :
    Atom S ({x}+X) := by
  constructor
  · unfold Admit
    rw [shift_sum,shift_card]
    exact h.ok
  · intro Y he
    rw [shift_sum,shift_card]
    exact h.bound _ he
  · intro Y he e
    rw [shift_sum,shift_card] at e
    rw [shift_card]
    exact h.tiny _ he e

theorem choose_atom (s : (0 : G) ∈ S) (ok : Admit S A) :
    ∃ X : Finset G, 0 ∈ X ∧ Atom S X := by
  classical
  let F := (univ : Finset (Finset G)).filter (Admit S)
  have mem (Y : Finset G) : Y ∈ F ↔ Admit S Y := by simp [F]
  let b (Y : Finset G) := #(Y+S) - #Y
  have inc (Y : Finset G) : #Y ≤ #(Y+S) := card_le_card (grow s)
  obtain ⟨Y,hy,mi⟩ := F.exists_min_image b ⟨A,(mem A).mpr ok⟩
  let M := F.filter (fun T => b T = b Y)
  have ny : Y ∈ M := mem_filter.mpr ⟨hy,rfl⟩
  obtain ⟨X,hx,tiny⟩ := M.exists_min_image card ⟨Y,ny⟩
  obtain ⟨fx,eq⟩ := mem_filter.mp hx
  have atom : Atom S X := by
    refine ⟨(mem X).mp fx,?_,?_⟩
    · intro T ht
      have le := mi T ((mem T).mpr ht)
      have i := inc X
      have j := inc T
      dsimp [b] at le eq
      omega
    · intro T ht rev
      have ft := (mem T).mpr ht
      have le := mi T ft
      apply tiny
      refine mem_filter.mpr ⟨ft, ?_⟩
      have i := inc X
      have j := inc T
      dsimp [b] at le eq ⊢
      omega
  have two := atom.ok.1
  obtain ⟨x,xx⟩ := card_pos.mp (show 0 < #X by omega)
  exact ⟨_,(shift_mem (-x) X).mpr ⟨x,xx,neg_add_cancel x⟩,translate atom (-x)⟩

/-- Negating the exterior gives another minimizer. -/
theorem exterior (h : Atom S X) : #X + #(X+S) ≤ #(univ : Finset G) := by
  let D := -(univ \ (X+S))
  have size : #D = #(univ : Finset G) - #(X+S) := by
    unfold D
    rw [card_neg,card_sdiff_of_subset (subset_univ _)]
  have dis : Disjoint (D+S) (-X) := by
    apply disjoint_left.mpr
    intro v hv hx
    obtain ⟨u,hu,s,hs,rfl⟩ := mem_add.mp hv
    have hu' := (mem_sdiff.mp (mem_neg'.mp hu)).2
    apply hu'
    simpa [neg_add] using in_left (mem_neg'.mp hx) hs
  have cnt := card_union_of_disjoint dis
  rw [card_neg] at cnt
  have le := card_le_card (subset_univ ((D+S) ∪ -X))
  obtain ⟨two,space⟩ := h.ok
  have sm := h.tiny D ⟨by omega,by omega⟩ (by omega)
  omega

theorem overlap (h : Atom S X) (k : Atom S Y)
    (same : #X = #Y) (meet : 2 ≤ #(X ∩ Y)) : X = Y := by
  have ii : Admit S (X ∩ Y) := by
    have inc : (X ∩ Y)+S ⊆ X+S := enlarge inter_subset_left (by exact le_rfl)
    exact ⟨meet, (Nat.add_le_add_right (card_le_card inc) _).trans h.ok.2⟩
  have sum : #(X+S) = #(Y+S) := by
    have h1 := h.bound Y k.ok
    have h2 := k.bound X h.ok
    omega
  have sub : (X ∩ Y)+S ⊆ (X+S) ∩ (Y+S) :=
    subset_inter (enlarge inter_subset_left (by exact le_rfl))
      (enlarge inter_subset_right (by exact le_rfl))
  have a1 := card_union_add_card_inter X Y
  have a2 := card_union_add_card_inter (X+S) (Y+S)
  rw [← union_add] at a2
  have a3 := card_le_card sub
  have a4 := h.bound _ ii
  have big : Admit S (X ∪ Y) := by
    have ext := exterior h
    have inc := card_le_card (subset_union_left : X ⊆ X ∪ Y)
    exact ⟨h.ok.1.trans inc,by omega⟩
  have a5 := h.bound _ big
  have tiny := h.tiny _ ii (by omega)
  have ex := eq_of_subset_of_card_le (inter_subset_left : X ∩ Y ⊆ X) tiny
  have ey := eq_of_subset_of_card_le (inter_subset_right : X ∩ Y ⊆ Y)
    (by omega)
  exact ex.symm.trans ey

def Sidon (X : Finset G) : Prop :=
  ∀ x y : G, x ≠ y → #(({x}+X : Finset G) ∩ ({y}+X)) ≤ 1

theorem dichotomy (h : Atom S X) (zero : (0 : G) ∈ X) :
    X = per X ∨ Sidon X := by
  by_cases hp : ∃ t ∈ per X, t ≠ 0
  · obtain ⟨t,ht,nz⟩ := hp
    left
    apply Subset.antisymm
    · intro x hx
      have u : x ∈ ({x}+X : Finset G) := (shift_mem x X).mpr ⟨0,zero,add_zero x⟩
      have pt : t ∈ per ({x}+X : Finset G) := by
        rw [add_comm ({x} : Finset G)]
        exact period_sum (show per X ⊆ per X from by exact le_rfl) ht
      have pair : ({x,x+t} : Finset G) ⊆ X ∩ ({x}+X) := by
        intro v hv
        rcases mem_insert.mp hv with rfl | k
        · exact mem_inter.mpr ⟨hx,u⟩
        · rw [mem_singleton] at k
          exact k.symm ▸ mem_inter.mpr ⟨absorb hx ht,absorb u pt⟩
      have two := card_le_card pair
      have diff : x ≠ x+t := by simpa using nz
      rw [card_pair diff] at two
      have eq := overlap h (translate h x) (shift_card x X).symm two
      rw [mem_per]
      intro a
      conv_lhs => rw [eq]
      rw [shift_mem,add_comm a]
      simp
    · intro x hx
      simpa using absorb zero hx
  right
  intro x y ne
  by_contra! two
  have eq := overlap (translate h x) (translate h y)
    ((shift_card _ _).trans (shift_card _ _).symm) (by omega)
  apply hp
  refine ⟨x-y,?_,sub_ne_zero.mpr ne⟩
  rw [mem_per]
  intro a
  have shift (z v : G) : z+v ∈ ({z}+X : Finset G) ↔ v ∈ X := by
    rw [shift_mem]
    simp
  rw [← shift y (a+(x-y)),← eq,show y+(a+(x-y)) = x+a by abel,shift]


open KneserProof

omit [Fintype G] in
theorem two_shifts (si : Sidon X) (t : 2 ≤ #Y) :
    #X + #X ≤ #(Y+X)+1 := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp t
  have inc := card_le_card (union_subset
    (shift_subset ha (show X ⊆ X by exact le_rfl))
    (shift_subset hb (show X ⊆ X by exact le_rfl)))
  have cnt := card_union_add_card_inter ({a}+X : Finset G) ({b}+X)
  rw [shift_card, shift_card] at cnt
  have le := si a b ne
  omega

omit [Fintype G] in
theorem three_shifts (si : Sidon X) (t : 3 ≤ #Y) :
    #X + #X + #X ≤ #(Y+X)+3 := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < #Y by omega)
  obtain ⟨c,hc,na,nb⟩ : ∃ c ∈ Y, c ≠ a ∧ c ≠ b := by
    by_contra! eq
    have inc : Y ⊆ ({a,b} : Finset G) := by
      intro z hz
      by_cases e : z = a
      · simp [e]
      · simp [eq z hz e]
    have bound := card_le_card inc
    rw [card_pair ne] at bound
    omega
  let P : Finset G := {a}+X
  let Q : Finset G := {b}+X
  let R : Finset G := {c}+X
  have rp : #(R ∩ P) ≤ 1 := si c a na
  have rq : #(R ∩ Q) ≤ 1 := si c b nb
  have pq : #(P ∩ Q) ≤ 1 := si a b ne
  have split : R ∩ (P ∪ Q) ⊆ R ∩ P ∪ R ∩ Q := by
    intro v hv
    simp only [mem_inter,mem_union] at hv ⊢
    tauto
  have cut := (card_le_card split).trans (card_union_le _ _)
  have inc : R ∪ (P ∪ Q) ⊆ Y+X :=
    union_subset (shift_subset hc (by exact le_rfl)) (union_subset
      (shift_subset ha (by exact le_rfl)) (shift_subset hb (by exact le_rfl)))
  have all := card_le_card inc
  have step := card_union_add_card_inter P Q
  have step' := card_union_add_card_inter R (P ∪ Q)
  have p : #P = #X := shift_card _ _
  have q : #Q = #X := shift_card _ _
  have r : #R = #X := shift_card _ _
  omega

theorem disjoint_shifts (no : x-y ∉ per T) :
    Disjoint ({x}+per T : Finset G) ({y}+per T) := by
  apply disjoint_left.mpr
  intro z zx zy
  apply no
  rw [show x-y = (z-y) + -(z-x) by abel]
  exact per_add (piece zy) (per_neg (piece zx))

theorem disjoint_count (zx : (0 : G) ∈ X) (miss : ¬ X ⊆ per T) :
    #(per T) + #(per T) ≤ #(X+per T) := by
  obtain ⟨x,hx,no⟩ : ∃ x ∈ X, x ∉ per T := by
    by_contra! all
    exact miss (fun v hv => all v hv)
  have dis := disjoint_shifts (T := T) (x := x) (y := 0) (by simpa using no)
  have cnt := card_union_of_disjoint dis
  rw [shift_card, shift_card] at cnt
  rw [← cnt]
  exact card_le_card (union_subset (shift_subset hx (by exact le_rfl))
    (shift_subset zx (by exact le_rfl)))

theorem grows (zx : (0 : G) ∈ X) (si : Sidon X) (miss : ¬ X ⊆ per T) :
    #X + #(per T) ≤ #(X+per T)+1 := by
  by_cases big : 2 ≤ #(per T)
  · have low := disjoint_count zx miss
    have high := two_shifts si big
    rw [add_comm (per T) X] at high
    omega
  have low : #X ≤ #(X+per T) := card_le_card (grow (zero_per _))
  omega

theorem atom_pair (zx : (0 : G) ∈ X) (si : Sidon X) (gen : Spans X)
    (ok : Admit X A) (le : #(A+X)+1 ≤ #A + #X) : #X ≤ 2 := by
  by_contra! three
  obtain ⟨Y,zy,ay⟩ := choose_atom zx ok
  have step := ay.bound _ ok
  have lower := two_shifts si ay.ok.1
  have room := ay.ok.2
  rcases dichotomy ay zy with group | sy
  · have miss : ¬ X ⊆ per Y := by
      intro sub
      have eq := gen (per Y) sub (saturate (period_subgroup _))
      have inc : Y ⊆ Y+X := grow zx
      have all : Y = univ := group.trans eq
      have cnt := card_le_card inc
      rw [all] at cnt
      rw [all] at room
      omega
    have bigger := disjoint_count zx miss
    rw [← group,add_comm X Y] at bigger
    omega
  have high := two_shifts sy (show 2 ≤ #X by omega)
  rw [add_comm X Y] at high
  have triple := three_shifts si (show 3 ≤ #Y by omega)
  omega

/-- Two distinct occupied cosets share fewer than one coset of holes. -/
theorem dense_pair (ha : a ∈ A) (hb : b ∈ A)
    (small : #(A+per T)+1 ≤ #A + #(per T)) (diff : a-b ∉ per T) :
    #(per T) < #(A ∩ ({a}+per T : Finset G)) + #(A ∩ ({b}+per T : Finset G)) := by
  let P : Finset G := {a}+per T
  let Q : Finset G := {b}+per T
  have p : P ⊆ A+per T := shift_subset ha (by exact le_rfl)
  have q : Q ⊆ A+per T := shift_subset hb (by exact le_rfl)
  have g : A ⊆ A+per T := grow (zero_per _)
  have cnt := card_le_card (union_subset g (union_subset p q))
  have sum := card_union_add_card_inter A (P ∪ Q)
  have two : #(P ∪ Q) = #(per T) + #(per T) := by
    rw [card_union_of_disjoint (disjoint_shifts diff)]
    exact congrArg₂ (· + ·) (shift_card _ _) (shift_card _ _)
  have split : A ∩ (P ∪ Q) ⊆ A ∩ P ∪ A ∩ Q := by
    intro v hv
    simp only [mem_inter,mem_union] at hv ⊢
    tauto
  have cut := (card_le_card split).trans (card_union_le _ _)
  change #(per T) < #(A ∩ P) + #(A ∩ Q)
  omega

theorem sparse_pair (sa : Sym A) (hz : z-(a-b) ∈ per T)
    (no : z ∉ A+A) :
    #(A ∩ ({a}+per T : Finset G)) + #(A ∩ ({b}+per T : Finset G)) ≤ #(per T) := by
  let P : Finset G := {a}+per T
  let Q : Finset G := {b}+per T
  have sub : ({z}+(A ∩ Q) : Finset G) ⊆ P \ (A ∩ P) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := (shift_mem _ _).mp hv
    obtain ⟨ay,qy⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨coset ?_,fun u => no ?_⟩
    · rw [show z+y-a = (z-(a-b))+(y-b) by abel]
      exact per_add hz (piece qy)
    · simpa using in_left (mem_inter.mp u).1 (sa y ay)
  have cnt := card_le_card sub
  rw [shift_card,card_sdiff_of_subset inter_subset_right] at cnt
  have inc := card_le_card (inter_subset_right : A ∩ P ⊆ P)
  have p : #P = #(per T) := shift_card _ _
  change #(A ∩ P) + #(A ∩ Q) ≤ #(per T)
  omega

theorem group_case (ha : (0 : G) ∈ A) (sa : Sym A) (gen : Spans A)
    (ap : per (A+A) = {0}) (ok : Admit A (per T))
    (small : #(A+per T)+1 ≤ #A + #(per T)) : False := by
  obtain ⟨two,space⟩ := ok
  obtain ⟨x,hx,no⟩ : ∃ x ∈ A, x ∉ per T := by
    by_contra! all
    have eq := gen (per T) (fun v hv => all v hv) (saturate (period_subgroup _))
    have cnt := card_le_card (grow (A := per T) ha)
    rw [eq] at cnt space
    omega
  have cover : A+A+per T ⊆ A+A := by
    intro z hz
    obtain ⟨u,hu,v,hv,e⟩ := mem_add.mp hz
    obtain ⟨a,aa,b,ab,rfl⟩ := mem_add.mp hu
    by_contra bad
    have h : z-(a- -b) ∈ per T := by
      rw [← e,sub_neg_eq_add,add_sub_cancel_left]
      exact hv
    by_cases same : a- -b ∈ per T
    · have zt : z ∈ per T := by simpa using per_add h same
      have p := sparse_pair (a := x) (b := x) sa
        (show z-(x-x) ∈ per T by simpa using zt) bad
      have q := sparse_pair (a := 0) (b := 0) sa
        (show z-(0-0) ∈ per T by simpa using zt) bad
      have d := dense_pair hx ha small (by simpa using no)
      omega
    exact (dense_pair aa (sa b ab) small same).not_ge (sparse_pair sa h bad)
  have eq : A+A+per T = A+A := Subset.antisymm cover (grow (zero_per _))
  have full := period_right (A+A) T
  rw [eq,ap] at full
  have cnt := card_le_card full
  rw [card_singleton] at cnt
  omega

theorem closed_per (zero : (0 : G) ∈ L) (add : L+L ⊆ L) :
    L = per L := by
  apply Subset.antisymm
  · intro x hx
    have eq : ({x}+L : Finset G) = L :=
      eq_of_subset_of_card_le ((shift_subset hx (by exact le_rfl)).trans add)
        (shift_card x L).ge
    rw [mem_per]
    intro y
    conv_lhs => rw [← eq]
    rw [shift_mem,add_comm y]
    simp
  · intro x hx
    simpa using absorb zero hx

theorem hull (no : ¬ Spans X) (zero : (0 : G) ∈ X) :
    ∃ L : Finset G, X ⊆ L ∧ L + L ⊆ L ∧ Sym L ∧ L ≠ univ ∧
      ∀ U : Finset G, X ⊆ U → U + U ⊆ U → L ⊆ U := by
  classical
  let P (x : G) := ∀ U : Finset G, X ⊆ U → U + U ⊆ U → x ∈ U
  let M := univ.filter P
  have test (x : G) : x ∈ M ↔ P x := by simp [M]
  have inc : X ⊆ M := fun x hx => (test _).mpr (fun _ h _ => h hx)
  have add : M + M ⊆ M := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact (test _).mpr (fun U h g =>
      g (in_left ((test _).mp hx U h g) ((test _).mp hy U h g)))
  have small (U : Finset G) (i : X ⊆ U) (f : U+U ⊆ U) : M ⊆ U :=
    fun _ h => (test _).mp h U i f
  refine ⟨M,inc,add,?_,?_,small⟩
  · rw [closed_per (inc zero) add]
    exact sym_per _
  · intro eq
    apply no
    intro U i f
    have s := small U i f
    rw [eq] at s
    exact Subset.antisymm (subset_univ _) s

/-- An incomplete coset accounts for the entire allowed increase. -/
theorem within_coset (kn : Kneser G) (zx : (0 : G) ∈ X) (si : Sidon X)
    (small : #(A+X)+1 ≤ #A+#X) (inc : X ⊆ L) (add : L+L ⊆ L)
    (least : ∀ U : Finset G, X ⊆ U → U + U ⊆ U → L ⊆ U)
    (ha : a ∈ A) (ht : t ∈ L) (no : a+t ∉ A+X) :
    ∀ v ∈ (A+X) \ A, v-a ∈ L := by
  let P : Finset G := {a}+L
  let B := A ∩ P
  have ab : a ∈ B := mem_inter.mpr ⟨ha,coset (by simpa using inc zx)⟩
  have inside : B+X ⊆ A+X := enlarge inter_subset_left (by exact le_rfl)
  have miss : ¬ X ⊆ per (B+X) := by
    intro i
    have sub := least _ i (saturate (period_subgroup _))
    exact no (inside (absorb (grow zx ab) (sub ht)))
  have bound := grows zx si miss
  have strong := kn B X ⟨a,ab⟩ ⟨0,zx⟩
  have lift : #B ≤ #(B+per (B+X)) := card_le_card (grow (zero_per _))
  have stay (v : G) (hv : v ∈ B+X) : v-a ∈ L := by
    obtain ⟨b,hb,x,hx,rfl⟩ := mem_add.mp hv
    rw [show b+x-a = b-a+x by abel]
    exact add (in_left (piece (mem_inter.mp hb).2) (inc hx))
  have sub : (B+X) \ B ⊆ (A+X) \ A := by
    intro v hv
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨inside h,fun i => n (mem_inter.mpr ⟨i,coset (stay v h)⟩)⟩
  have eq : (B+X) \ B = (A+X) \ A := by
    apply eq_of_subset_of_card_le sub
    rw [card_sdiff_of_subset (grow zx),card_sdiff_of_subset (grow zx)]
    omega
  rw [← eq]
  exact fun v hv => stay v (mem_sdiff.mp hv).1

theorem off_coset (inc : X ⊆ L) (add : L+L ⊆ L) (sym : Sym L)
    (least : ∀ U : Finset G, X ⊆ U → U + U ⊆ U → L ⊆ U)
    (stay : ∀ v ∈ (A+X) \ A, v-a ∈ L) :
    Quasi A L := by
  classical
  let U := L.filter (fun x => ∀ b ∈ A, b-a ∉ L → b+x ∈ A)
  have diff (b x : G) (no : b-a ∉ L) (hx : x ∈ L) : b+x-a ∉ L := by
    intro h
    apply no
    rw [show b-a = b+x-a + -x by abel]
    exact add (in_left h (sym _ hx))
  have part : X ⊆ U := by
    intro x hx
    refine mem_filter.mpr ⟨inc hx,?_⟩
    intro b hb no
    by_contra n
    exact diff b x no (inc hx) (stay _ (mem_sdiff.mpr ⟨in_left hb hx,n⟩))
  have cl : U+U ⊆ U := by
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
    obtain ⟨lx,px⟩ := mem_filter.mp hx
    obtain ⟨ly,py⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨add (in_left lx ly),?_⟩
    intro b hb no
    rw [← add_assoc]
    exact py _ (px _ hb no) (diff b x no lx)
  apply quasi_from_coset sym add (b := a)
  intro b hb no h hh
  exact (mem_filter.mp (least _ part cl hh)).2 b hb no

theorem proper_atom (kn : Kneser G)
    (zx : (0 : G) ∈ X) (atom : Atom A X) (si : Sidon X) (ne : X ≠ per X)
    (no : ¬ Spans X) (small : #(A+X)+1 ≤ #A+#X) :
    ∃ L : Finset G, 0 ∈ L ∧ Sym L ∧ L+L ⊆ L ∧ L ≠ univ ∧
      (∃ h ∈ L, h ≠ 0) ∧ Quasi A L := by
  obtain ⟨L,inc,add,sym,proper,least⟩ := hull no zx
  refine ⟨L,inc zx,sym,add,proper,?_,?_⟩
  · obtain ⟨a,ha,b,hb,diff⟩ := one_lt_card.mp atom.ok.1
    by_cases e : a = 0
    · exact ⟨b,inc hb,fun k => diff (e.trans k.symm)⟩
    exact ⟨a,inc ha,e⟩
  have missing : ∃ a ∈ A, ∃ t ∈ L, a+t ∉ A+X := by
    by_contra! all
    have sub : A+L ⊆ A+X := by
      intro v hv
      obtain ⟨a,ha,t,ht,rfl⟩ := mem_add.mp hv
      exact all a ha t ht
    rw [add_comm A L,add_comm A X] at sub
    obtain ⟨two,space⟩ := atom.ok
    have ok : Admit A L :=
      ⟨two.trans (card_le_card inc),(Nat.add_le_add_right (card_le_card sub) _).trans space⟩
    have cnt := atom.bound _ ok
    have lo := card_le_card sub
    have eq := eq_of_subset_of_card_le inc (by omega)
    apply ne
    rw [eq]
    exact closed_per (inc zx) add
  obtain ⟨a,ha,t,ht,miss⟩ := missing
  exact off_coset inc add sym least (within_coset kn zx si small inc add least ha ht miss)

/-- Starting from any point, the first exit is reached before repeating. -/
theorem first_exit (gen : Spans ({0,t} : Finset G)) (proper : A ≠ univ)
    (u : G) (hu : u ∈ A) :
    ∃ j : ℕ, j < #A ∧ u + j • t ∈ A ∧ u + j • t + t ∉ A := by
  classical
  let U := (univ : Finset G).filter fun v => ∃ i : ℕ, i • t = v
  have all : U = univ := by
    apply gen
    · intro v hv
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hv with rfl | eq
      · exact ⟨0,zero_smul _ _⟩
      · exact ⟨1,(one_smul ℕ t).trans (mem_singleton.mp eq).symm⟩
    · intro v hv
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hv
      obtain ⟨i,hi⟩ := (mem_filter.mp ha).2
      obtain ⟨j,hj⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _,i+j,by rw [add_smul,hi,hj]⟩
  have exists_out : ∃ i : ℕ, u + i • t ∉ A := by
    by_contra! full
    apply proper
    apply Subset.antisymm (subset_univ _)
    intro v _
    have inside : v-u ∈ U := by rw [all]; exact mem_univ _
    obtain ⟨i,hi⟩ := (mem_filter.mp inside).2
    simpa [hi] using full i
  let n := Nat.find exists_out
  have out : u + n • t ∉ A := Nat.find_spec exists_out
  have before (i : ℕ) (hi : i < n) : u + i • t ∈ A :=
    of_not_not (Nat.find_min exists_out hi)
  have pos : 0 < n := by
    by_contra! sm
    have e : n = 0 := by omega
    apply out
    simpa [e] using hu
  have inject : Set.InjOn (fun i : ℕ => u + i • t) (range n : Finset ℕ) := by
    have diff (i j : ℕ) (lt : i < j) (hj : j < n) (eq : u+i•t = u+j•t) : False := by
      have h := before (i+(n-j)) (by omega)
      have e : j+(n-j) = n := by omega
      rw [add_smul,← add_assoc,eq,add_assoc,← add_smul,e] at h
      exact out h
    intro i hi j hj eq
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    exact le_antisymm (le_of_not_gt (fun lt => diff j i lt li eq.symm))
      (le_of_not_gt (fun lt => diff i j lt lj eq))
  have sub : (range n).image (fun i : ℕ => u + i • t) ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact before i (mem_range.mp hi)
  have bound := card_le_card sub
  rw [card_image_iff.mpr inject,card_range] at bound
  refine ⟨n-1,by omega,before _ (by omega),?_⟩
  rw [add_assoc,← succ_nsmul,show n-1+1 = n by omega]
  exact out

theorem interval_of_exit (zero : (0 : G) ∈ A) (proper : A ≠ univ)
    (gen : Spans ({0,t} : Finset G)) (le : #(A+({0,t} : Finset G)) ≤ #A+1) :
    Progression A := by
  have subset : A ⊆ A+({0,t} : Finset G) := grow (by simp)
  have bound : #((A+({0,t} : Finset G)) \ A) ≤ 1 := by
    rw [card_sdiff_of_subset subset]
    omega
  have exit (v : G) (hv : v ∈ A) (last : v+t ∉ A) :
      v+t ∈ (A+({0,t} : Finset G)) \ A :=
    mem_sdiff.mpr ⟨in_left hv (by simp),last⟩
  obtain ⟨k,_,hk,ek⟩ := first_exit gen proper 0 zero
  let e := (0 : G) + k • t
  let P := (range #A).image (fun j : ℕ => e + j • (-t))
  have inc : A ⊆ P := by
    intro u hu
    obtain ⟨j,sm,hj,ej⟩ := first_exit gen proper u hu
    have eq : e = u + j • t :=
      add_right_cancel (card_le_one.mp bound _ (exit _ hk ek) _ (exit _ hj ej))
    refine mem_image.mpr ⟨j,mem_range.mpr sm,?_⟩
    rw [eq,smul_neg]
    simp
  have same : A = P :=
    eq_of_subset_of_card_le inc (card_image_le.trans (card_range _).le)
  refine ⟨e,-t,fun x => ?_⟩
  conv_lhs => rw [same]
  simp [P]

theorem pair_progression (zx : (0 : G) ∈ X) (gen : Spans X)
    (few : #X = 2) (za : (0 : G) ∈ A) (proper : A ≠ univ)
    (small : #(A+X)+1 ≤ #A+#X) :
    Progression A := by
  obtain ⟨t,ht,ne⟩ : ∃ t ∈ X, t ≠ 0 := by
    by_contra! all
    have sub : X ⊆ {0} := fun x hx => mem_singleton.mpr (all x hx)
    have cnt := card_le_card sub
    rw [card_singleton] at cnt
    omega
  have eq : ({0,t} : Finset G) = X := by
    apply eq_of_subset_of_card_le
    · exact insert_subset zx (singleton_subset_iff.mpr ht)
    · rw [card_pair ne.symm,few]
  apply interval_of_exit (t := t) za proper
  · rwa [eq]
  rw [eq]
  omega

theorem structure_of_self (kn : Kneser G) (za : (0 : G) ∈ A) (sa : Sym A)
    (gen : Spans A) (two : 2 ≤ #A) (room : #A+#A < #(univ : Finset G))
    (exact_size : #(A+A)+1 = #A+#A) (ap : per (A+A) = {0}) :
    Progression A ∨ ∃ L : Finset G, 0 ∈ L ∧ Sym L ∧ L+L ⊆ L ∧ L ≠ univ ∧
      (∃ h ∈ L, h ≠ 0) ∧ Quasi A L := by
  have ok : Admit A A := ⟨two,by omega⟩
  have proper : A ≠ univ := by intro e; rw [e] at room; omega
  obtain ⟨X,zx,atom⟩ := choose_atom za ok
  have small := atom.bound _ ok
  rw [add_comm X A] at small
  have le : #(A+X)+1 ≤ #A+#X := by omega
  have ne : X ≠ per X := by
    intro e
    apply group_case (T := X) za sa gen ap
    · rw [← e]; exact atom.ok
    · rw [← e]; exact le
  have si := (dichotomy atom zx).resolve_left ne
  by_cases spans : Spans X
  · have ok' : Admit X A := by
      refine ⟨two,?_⟩
      rw [add_comm A X]
      exact atom.ok.2
    have few := le_antisymm (atom_pair zx si spans ok' le) atom.ok.1
    exact Or.inl (pair_progression zx spans few za proper le)
  exact Or.inr (proper_atom kn zx atom si ne spans le)

end OddCirculant.Atoms



namespace OddCirculant

open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {a : ℕ → Finset G} {n : ℕ} {A L : Finset G}

theorem all_progressions [IsAddCyclic G] (kn : Kneser G)
    (hn : Odd n) (size : 3 ≤ #(univ : Finset G))
    (cycle : ∀ i, a (i + n) = a i) (next : ∀ i, a (i + 1) = Step (a i))
    (long : ∀ i, a (i + 2) ≠ a i)
    (closed : (0 : G) ∈ a 0) (sa : Sym (a 0)) (gen : Spans (a 0))
    (largest : ∀ i, #(a i) ≤ #(a 0)) (i : ℕ) :
    Progression (a i) ∧ #(a i) + #(a i) < #(univ : Finset G) := by
  have h0 (j : ℕ) : (0 : G) ∈ a j := by
    cases j with
    | zero => exact closed
    | succ j => rw [next]; exact step_zero _
  have sym (j : ℕ) : Sym (a j) := by
    induction j with
    | zero => exact sa
    | succ j ih => rw [next]; exact sym_step ih
  have pos : 0 < n := by obtain ⟨k, e⟩ := hn; omega
  have spans := orbit_spans cycle next pos h0 gen
  have crit := rigidity kn hn cycle next long closed sa gen largest
  have eq (j : ℕ) : #(a j + a j) + 1 = #(a 0) + #(a 0) := by
    rw [(crit j).2.2, (crit j).2.1]
  have room : #(a i) + #(a i) < #(univ : Finset G) := by
    rw [(crit i).2.1]
    exact more_than_one_hole hn cycle next sym size eq
  refine ⟨?_, room⟩
  have two : 2 ≤ #(a i) := by
    by_contra! few
    have eq0 : a i = {0} := by
      apply Eq.symm
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (h0 i))
        (by rw [card_singleton]; omega)
    have full : a i = univ := spans i _ (by exact le_rfl) (by simp [eq0])
    rw [full] at few
    omega
  rcases Atoms.structure_of_self kn (h0 i) (sym i) (spans i) two room
      (crit i).2.2 (crit i).1 with ap | rest
  · exact ap
  · obtain ⟨L, zero, sl, add, proper, nz, q⟩ := rest
    exact (exclude_quasi hn cycle next i sym spans (h0 i) (crit i).1
      zero sl add proper nz q).elim

end OddCirculant

namespace OddCirculant

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {a : ℕ → Finset G} {n : ℕ}

/-- Shift to a largest state and use periodicity to read out the
conclusions at the original indices. -/
theorem intervals [IsAddCyclic G] (kn : Kneser G)
    (hn : Odd n) (size : 3 ≤ #(univ : Finset G))
    (cycle : ∀ i, a (i + n) = a i) (next : ∀ i, a (i + 1) = Step (a i))
    (long : ∀ i, a (i + 2) ≠ a i)
    (closed : (0 : G) ∈ a 0) (sa : Sym (a 0)) (gen : Spans (a 0))
    (i : ℕ) : Progression (a i) ∧ #(a i) + #(a i) < #(univ : Finset G) ∧
    #(a i) = #(a 0) ∧ (0 : G) ∈ a i ∧ Sym (a i) ∧ Spans (a i) := by
  classical
  have pos : 0 < n := by obtain ⟨k, e⟩ := hn; omega
  have h0 (j : ℕ) : (0 : G) ∈ a j := by
    cases j with
    | zero => exact closed
    | succ j => rw [next]; exact step_zero _
  have sym (j : ℕ) : Sym (a j) := by
    induction j with
    | zero => exact sa
    | succ j ih => rw [next]; exact sym_step ih
  have spans := orbit_spans cycle next pos h0 gen
  let R := (univ : Finset (Finset G)).filter (fun B => ∃ k, a k = B)
  have mem (k : ℕ) : a k ∈ R := mem_filter.mpr ⟨mem_univ _, k, rfl⟩
  obtain ⟨B, hb, mx⟩ := R.exists_max_image card ⟨_, mem 0⟩
  obtain ⟨m, rfl⟩ := (mem_filter.mp hb).2
  let b : ℕ → Finset G := fun j => a (m+j)
  have bc (j : ℕ) : b (j+n) = b j := by simp only [b, ← add_assoc, cycle]
  have bn (j : ℕ) : b (j+1) = Step (b j) := by simp only [b, ← add_assoc, next]
  have bl (j : ℕ) : b (j+2) ≠ b j := by simp only [b, ← add_assoc]; exact long _
  have bm (j : ℕ) : #(b j) ≤ #(b 0) := mx _ (mem (m+j))
  have lap (j k : ℕ) : a (j+k*n) = a j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, cycle, ih]
  have shift (j : ℕ) : b (m*n-m+j) = a j := by
    have h : m ≤ m*n := Nat.le_mul_of_pos_right _ pos
    dsimp [b]
    rw [show m + (m*n-m+j) = j+m*n by omega, lap]
  have eq (j : ℕ) : #(a j) = #(b 0) := by
    rw [← shift j]
    exact (rigidity kn hn bc bn bl (h0 m) (sym m) (spans m) bm _).2.1
  have ap := all_progressions kn hn size bc bn bl (h0 m) (sym m)
    (spans m) bm (m*n-m+i)
  rw [shift] at ap
  exact ⟨ap.1, ap.2, (eq i).trans (eq 0).symm, h0 i, sym i, spans i⟩

end OddCirculant

namespace OddCirculant

open Finset
open scoped Pointwise
variable {p : ℕ} [NeZero p] {A : Finset (ZMod p)} {d : ZMod p}

theorem small_multiple {x P : ℤ} (h : P ∣ x) (lo : -P < x) (hi : x < P) :
    x = 0 := by
  obtain ⟨c, rfl⟩ := h
  have hp : 0 < P := by omega
  rcases lt_trichotomy c 0 with lt | eq | gt
  · have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hp.le
    nlinarith
  · simp [eq]
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hp.le
    nlinarith

theorem unit_of_spans (gen : Spans A) (inc : ∀ x ∈ A, ∃ k : ZMod p, k * d = x) :
    IsUnit d := by
  classical
  let U := (univ : Finset (ZMod p)).filter (fun x => ∃ k : ZMod p, k * d = x)
  have eq : U = univ := by
    apply gen U (fun x hx => mem_filter.mpr ⟨mem_univ _, inc x hx⟩)
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨k,rfl⟩ := (mem_filter.mp hx).2
    obtain ⟨l,rfl⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, k+l, add_mul k l d⟩
  have one : 1 ∈ U := eq.symm ▸ mem_univ _
  obtain ⟨k, hk⟩ := (mem_filter.mp one).2
  exact ⟨⟨d, k, (mul_comm d k).trans hk, hk⟩, rfl⟩

def Center (A : Finset (ZMod p)) (u : ℕ) (d : ZMod p) : Prop :=
  ∀ x, x ∈ A ↔ ∃ j : ℤ, -(u : ℤ) ≤ j ∧ j ≤ u ∧ (j : ZMod p) * d = x

/-- The zero of the progression fixes an integer origin. The interval
and its reflection both fit in one injective coordinate chart. -/
theorem centered (ap : Progression A) (room : #A + #A < p)
    (zero : (0 : ZMod p) ∈ A) (sym : Sym A) (gen : Spans A) :
    ∃ (u : ℕ) (d : ZMod p), 1 ≤ u ∧ #A = 2*u+1 ∧ IsUnit d ∧ Center A u d := by
  obtain ⟨b,d,mem⟩ := ap
  obtain ⟨u, hu, he⟩ := (mem 0).mp zero
  have translate (j : ℕ) : b + j • d = (((j : ℤ) - u : ℤ) : ZMod p) * d := by
    have eb : b = -(u • d) := eq_neg_of_add_eq_zero_left he
    rw [eb, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have unit : IsUnit d := by
    apply unit_of_spans gen
    intro x hx
    obtain ⟨j, _, rfl⟩ := (mem x).mp hx
    exact ⟨_, (translate j).symm⟩
  have flip (j : ℕ) (hj : j < #A) : ∃ i : ℕ, i < #A ∧ i+j = 2*u := by
    obtain ⟨i,hi,h⟩ := (mem _).mp (sym _ ((mem _).mpr ⟨j,hj,rfl⟩))
    rw [translate i, translate j, ← neg_mul, ← Int.cast_neg] at h
    have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (unit.mul_right_cancel h)
    have z := small_multiple dv (by omega) (by omega)
    exact ⟨i, hi, by omega⟩
  obtain ⟨i,hi,h⟩ := flip 0 (by omega)
  obtain ⟨j,hj,e⟩ := flip (#A-1) (by omega)
  have card : #A = 2*u+1 := by omega
  have pos : 1 ≤ u := by
    by_contra bad
    have one : A = {0} := by
      symm
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr zero) (by rw [card_singleton]; omega)
    have eq : A = univ := gen _ (by exact le_rfl) (by simp [one])
    rw [eq, card_univ, ZMod.card] at room
    omega
  refine ⟨u,d,pos,card,unit,?_⟩
  intro x
  rw [mem]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(k:ℤ)-u, by omega, by omega, (translate k).symm⟩
  · rintro ⟨k,hk,ku,rfl⟩
    refine ⟨(k+u).toNat, by omega, ?_⟩
    rw [translate, show (((k+u).toNat : ℤ) - u) = k by omega]

end OddCirculant
end

section
/-!
# From the general cyclic argument to the graph statement

The all-order converse and walk-to-sumset reduction are proved in
the preceding sections. The integer bound at the end of `PrimeOrbit`
does not require a prime. Cancellation here uses units throughout.
-/

open Finset SimpleGraph Function
open scoped Pointwise
open OddMetamourPeriodsOfCirculantGraphsCycles

namespace OddCirculant

variable {p : ℕ} {S : Finset (ZMod p)}

theorem connected_spans [NeZero p] (hz : (0 : ZMod p) ∉ S) (sym : Sym S)
    (conn : (circulantGraph (S : Set (ZMod p))).Connected) :
    Spans (insert 0 S) := by
  intro U sub add
  have walk {x y : ZMod p} (w : (circulantGraph (S : Set (ZMod p))).Walk x y) :
      y - x ∈ U := by
    induction w with
    | nil => simpa using sub (mem_insert_self _ _)
    | cons edge _ ih =>
      have inc := (circulantGraph_adj_iff hz sym _ _).mp edge
      simpa using add (in_left ih (sub (mem_insert_of_mem inc)))
  apply eq_univ_of_forall
  intro x
  obtain ⟨w⟩ := conn.preconnected 0 x
  simpa using walk w

theorem closed_inj {S T : Finset (ZMod p)}
    (hs : (0 : ZMod p) ∉ S) (ht : (0 : ZMod p) ∉ T)
    (eq : insert 0 S = insert 0 T) : S = T := by
  have h := congrArg (fun A : Finset (ZMod p) => erase A 0) eq
  simpa [hs, ht] using h

theorem turn (S : Finset (ZMod p)) :
    insert 0 (twoStepSet S) = Step (insert 0 S) := by
  rw [twoStepSet, PrimeOrbit.closedSumset_eq_add, Step]

variable [NeZero p]

theorem initial_intervals (kn : Kneser (ZMod p))
    (size : 3 ≤ p) (hz : (0 : ZMod p) ∉ S) (sym : Sym S)
    (conn : (circulantGraph (S : Set (ZMod p))).Connected)
    {k : ℕ} (period : minimalPeriod twoStepSet S = k) (odd : Odd k) (many : 3 ≤ k) :
    ∃ (u : ℕ) (d e : ZMod p), 1 ≤ u ∧ 4*u+3 ≤ p ∧ IsUnit d ∧ IsUnit e ∧
       Center (insert 0 S) u d ∧ Center (insert 0 (twoStepSet S)) u e := by
  let a : ℕ → Finset (ZMod p) := fun i => insert 0 (twoStepSet^[i] S)
  have cycle (i : ℕ) : a (i+k) = a i := by
    have eq : twoStepSet^[k] S = S := period ▸ iterate_minimalPeriod
    dsimp [a]
    rw [iterate_add_apply, eq]
  have next (i : ℕ) : a (i+1) = Step (a i) := by
    change insert 0 (twoStepSet^[i.succ] S) = Step (insert 0 (twoStepSet^[i] S))
    rw [iterate_succ_apply', turn]
  have long (i : ℕ) : a (i+2) ≠ a i := by
    intro eq
    have h : twoStepSet^[(i+2)] S = twoStepSet^[i] S :=
      closed_inj (iterate_conn hz sym _).1 (iterate_conn hz sym _).1 eq
    have two : IsPeriodicPt twoStepSet 2 (twoStepSet^[i] S) := by
      rw [add_comm i, iterate_add_apply] at h
      exact h
    have pos : S ∈ periodicPts twoStepSet :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
    have bound := two.minimalPeriod_le (by decide)
    rw [minimalPeriod_apply_iterate pos i, period] at bound
    omega
  have sym0 : Sym (a 0) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · simp [a]
    · exact mem_insert_of_mem (sym x h)
  have all := intervals (a := a) kn odd (by simpa [ZMod.card] using size)
    cycle next long (mem_insert_self _ _) sym0 (connected_spans hz sym conn)
  obtain ⟨ap,room,_,z,s,g⟩ := all 0
  obtain ⟨ap',room',same,z',s',g'⟩ := all 1
  rw [card_univ, ZMod.card] at room room'
  obtain ⟨u,d,hu,card,ud,c⟩ := centered ap room z s g
  obtain ⟨v,e,_,vc,ue,c'⟩ := centered ap' room' z' s' g'
  have eq : v = u := by omega
  subst v
  exact ⟨u,d,e,hu,by omega,ud,ue,c,c'⟩

end OddCirculant

namespace OddCirculant

open OddMetamourPeriodsOfCirculantGraphsCycles.PrimeOrbit

variable {p u : ℕ} [NeZero p] {d e : ZMod p} {S : Finset (ZMod p)}

omit [NeZero p] in
theorem center_as_image {A : Finset (ZMod p)} (c : Center A u d) :
    A = (Icc (-(u : ℤ)) u).image (fun j : ℤ => (j : ZMod p) * d) := by
  ext x
  simp only [c x, mem_image, mem_Icc, and_assoc]

omit [NeZero p] in
theorem nonzero_mul (unit : IsUnit e) {m : ℤ} (pos : 0 < m) (small : m < p) :
    (m : ZMod p) * e ≠ 0 := by
  intro zero
  apply intCast_ne_zero_of_lt (p := p) pos small
  exact unit.mul_right_cancel (zero.trans (zero_mul e).symm)

/-- An interval at one step and another at its successor force a cycle
or the order-eleven square. At order twelve neither 3 nor 4 is a unit. -/
theorem restrict_radius (pos : 1 ≤ u) (size : 4*u+3 ≤ p)
    (ud : IsUnit d) (ue : IsUnit e)
    (c : Center (insert 0 S) u d) (f : Center (insert 0 (twoStepSet S)) u e) :
    (u = 1 ∧ Odd p) ∨ (u = 2 ∧ p = 11) := by
  have image := center_as_image c
  have far (m : ℤ) (lo : 1 ≤ m) (hi : m ≤ u) :
      ∃ j : ℤ, Far u j ∧ (m : ZMod p) * e = (j : ZMod p) * d := by
    apply far_of_mem_twoStepSet image
    have inc := (f _).mpr ⟨m, by omega, hi, rfl⟩
    exact (mem_iff_of_zero_notMem (PrimeOrbit.zero_notMem_twoStepSet _) _).mpr
      ⟨inc, nonzero_mul ue (by omega) (by omega)⟩
  obtain ⟨j,hj,eq⟩ := far 1 le_rfl (by omega)
  rw [Int.cast_one, one_mul] at eq
  have uj : IsUnit (j : ZMod p) := isUnit_of_mul_isUnit_left (eq ▸ ue : IsUnit ((j : ZMod p)*d))
  have core := int_core (P := (p : ℤ)) (u := (u : ℤ)) (j := j)
    (by omega) (by omega) hj (by
      intro m lo hi
      obtain ⟨k,hk,em⟩ := far m lo hi
      refine ⟨k,hk,(ZMod.intCast_eq_intCast_iff_dvd_sub k (m*j) p).mp ?_⟩
      apply ud.mul_right_cancel
      rw [Int.cast_mul, mul_assoc, ← eq, em])
  unfold Far at hj
  rcases core with one | ⟨two,_,le⟩
  · left
    refine ⟨by omega, Nat.coprime_two_left.mp ((ZMod.isUnit_iff_coprime 2 p).mp ?_)⟩
    have cases : j = 2 ∨ j = -2 := by omega
    rcases cases with rfl | rfl <;> simpa using uj
  · right
    refine ⟨by omega, ?_⟩
    by_contra bad
    have twelve : p = 12 := by omega
    subst p
    have cases : j = 3 ∨ j = -3 ∨ j = 4 ∨ j = -4 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact (show ¬ (3 : ℕ).Coprime 12 by decide)
        ((ZMod.isUnit_iff_coprime 3 12).mp (by simpa using uj))
    · exact (show ¬ (3 : ℕ).Coprime 12 by decide)
        ((ZMod.isUnit_iff_coprime 3 12).mp (by simpa using uj))
    · exact (show ¬ (4 : ℕ).Coprime 12 by decide)
        ((ZMod.isUnit_iff_coprime 4 12).mp (by simpa using uj))
    · exact (show ¬ (4 : ℕ).Coprime 12 by decide)
        ((ZMod.isUnit_iff_coprime 4 12).mp (by simpa using uj))

end OddCirculant

namespace OddCirculant

variable {p : ℕ} [NeZero p]

/-- The two kinds of odd periodic labelled connected circulants. -/
theorem classification
    (size : 3 ≤ p) (S : Finset (ZMod p)) (hz : (0 : ZMod p) ∉ S) (sym : Sym S)
    (conn : (circulantGraph (S : Set (ZMod p))).Connected) (k : ℕ) :
    (minimalPeriod metamourGraph (circulantGraph (S : Set (ZMod p))) = k ∧
      Odd k ∧ 3 ≤ k) ↔
    ((∃ d : ZMod p, IsUnit d ∧ S = {d,-d}) ∧ Odd p ∧
      IsLeast (signedDoublingSet p) k ∧ Odd k ∧ 3 ≤ k) ∨
    (p = 11 ∧ (∃ d : ZMod p, IsUnit d ∧ S = {d,-d,2*d,-(2*d)}) ∧ k = 5) := by
  refine ⟨?_, odd_period_of_cycle_or_square_aux p size S k⟩
  rintro ⟨period,odd,many⟩
  rw [minimalPeriod_metamour_eq hz sym] at period
  obtain ⟨u,d,e,pos,room,ud,ue,c,f⟩ := initial_intervals (kneser _) size hz sym conn
    period odd many
  have : Fact (1 < p) := ⟨by omega⟩
  have img := center_as_image c
  rcases restrict_radius pos room ud ue c f with ⟨one,op⟩ | ⟨two,eleven⟩
  · have pair := PrimeOrbit.eq_pair_of_image hz ud.ne_zero one img
    refine Or.inl ⟨⟨d,ud,pair⟩, op, ?_, odd, many⟩
    rw [← period, pair]
    exact isLeast_minimalPeriod_pair (by omega) op ud
  · have nz : 2 * d ≠ 0 := by
      have h := nonzero_mul (m := 2) ud (by norm_num) (by omega)
      simpa using h
    have quad := PrimeOrbit.eq_quad_of_image hz ud.ne_zero nz two img
    refine Or.inr ⟨eleven, ⟨d,ud,quad⟩, ?_⟩
    rw [← period, quad]
    subst p
    exact eleven_dilate_minimalPeriod ud

end OddCirculant
end

