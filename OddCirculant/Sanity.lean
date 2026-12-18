/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddCirculant
import Mathlib.Tactic.ByContra

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`OddCirculant.Sanity`)

Concrete affirmative and negative unit tests for every specification definition
in `Challenge.lean` (`metamourGraph`, `signedDoublingSet`, and
`OddCirculant.Sym`), plus a canonical hypothesis-satisfiability witness for
`OddCirculant.classification` and concrete branch checks covering the odd-cycle
branch (`p = 7, k = 3`), the squared 11-cycle branch (`p = 11, k = 5`), and an
even-order negative instance (`p = 6, k = 3`).
-/

@[expose] public section

namespace OddCirculant.Sanity

open SimpleGraph Function OddMetamourPeriodsOfCirculantGraphsCycles

/-- Affirmative `metamourGraph` check: in `C_5`, vertices `0` and `2` are at
distance `2`, hence adjacent in `metamourGraph C_5`. -/
theorem sanity_metamourGraph_pos :
    (metamourGraph (circulantGraph (({1, -1} : Finset (ZMod 5)) : Set (ZMod 5)))).Adj 0 2 := by
  have hc := pair_conn (show (1 : ZMod 5) ≠ 0 by decide)
  rw [metamourGraph_circulantGraph_eq hc.1 hc.2,
    twoStepSet_pair (by omega) ⟨2, rfl⟩ isUnit_one]
  have hc2 := pair_conn (show (2 * (1 : ZMod 5)) ≠ 0 by decide)
  rw [circulantGraph_adj_iff hc2.1 hc2.2]
  decide

/-- Negative `metamourGraph` check: in `C_5`, adjacent vertices `0` and `1` are
at distance `1 ≠ 2`, hence not adjacent in `metamourGraph C_5`. -/
theorem sanity_metamourGraph_neg :
    ¬ (metamourGraph (circulantGraph (({1, -1} : Finset (ZMod 5)) : Set (ZMod 5)))).Adj 0 1 := by
  have hc := pair_conn (show (1 : ZMod 5) ≠ 0 by decide)
  rw [metamourGraph_circulantGraph_eq hc.1 hc.2,
    twoStepSet_pair (by omega) ⟨2, rfl⟩ isUnit_one]
  have hc2 := pair_conn (show (2 * (1 : ZMod 5)) ≠ 0 by decide)
  rw [circulantGraph_adj_iff hc2.1 hc2.2]
  decide

/-- Negative `metamourGraph` check: `metamourGraph` has no self-loops. -/
theorem sanity_metamourGraph_irrefl :
    ¬ (metamourGraph (circulantGraph (({1, -1} : Finset (ZMod 5)) : Set (ZMod 5)))).Adj 0 0 :=
  SimpleGraph.irrefl _

/-- Affirmative `signedDoublingSet` check: `3 ∈ signedDoublingSet 7` (`2^3 ≡ 1 mod 7`). -/
theorem sanity_signedDoublingSet_pos_7 : 3 ∈ signedDoublingSet 7 :=
  ⟨by decide, Or.inl (by decide)⟩

/-- Affirmative `signedDoublingSet` check: `2 ∈ signedDoublingSet 5` (`2^2 ≡ -1 mod 5`). -/
theorem sanity_signedDoublingSet_pos_5 : 2 ∈ signedDoublingSet 5 :=
  ⟨by decide, Or.inr (by decide)⟩

/-- Negative `signedDoublingSet` check: `0 ∉ signedDoublingSet 7`. -/
theorem sanity_signedDoublingSet_neg_zero : 0 ∉ signedDoublingSet 7 := by
  rintro ⟨h, -⟩
  omega

/-- Negative `signedDoublingSet` check: `1 ∉ signedDoublingSet 7`. -/
theorem sanity_signedDoublingSet_neg_one : 1 ∉ signedDoublingSet 7 := by
  rintro ⟨-, h | h⟩ <;> revert h <;> decide

/-- Negative `signedDoublingSet` check: `2 ∉ signedDoublingSet 7`. -/
theorem sanity_signedDoublingSet_neg_two : 2 ∉ signedDoublingSet 7 := by
  rintro ⟨-, h | h⟩ <;> revert h <;> decide

/-- Negative `signedDoublingSet` check: `signedDoublingSet 2` is empty. -/
theorem sanity_signedDoublingSet_empty_two (j : ℕ) : j ∉ signedDoublingSet 2 :=
  notMem_signedDoublingSet_two j

/-- Affirmative `IsLeast (signedDoublingSet 7) 3` calibration check (`μ(7) = 3`). -/
theorem sanity_isLeast_signedDoublingSet_7 : IsLeast (signedDoublingSet 7) 3 := by
  refine ⟨sanity_signedDoublingSet_pos_7, fun j hj => ?_⟩
  by_contra hlt
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact sanity_signedDoublingSet_neg_zero hj
  · exact sanity_signedDoublingSet_neg_one hj
  · exact sanity_signedDoublingSet_neg_two hj

/-- Affirmative `OddCirculant.Sym` check: `{1, -1} ⊆ ZMod 7` is negation-symmetric. -/
theorem sanity_sym_pos : OddCirculant.Sym ({1, -1} : Finset (ZMod 7)) :=
  (pair_conn (show (1 : ZMod 7) ≠ 0 by decide)).2

/-- Negative `OddCirculant.Sym` check: `{1} ⊆ ZMod 7` is not negation-symmetric. -/
theorem sanity_sym_neg : ¬ OddCirculant.Sym ({1} : Finset (ZMod 7)) := by
  intro h
  have h1 : (-1 : ZMod 7) ∈ ({1} : Finset (ZMod 7)) := h 1 (Finset.mem_singleton_self 1)
  revert h1
  decide

/-- Canonical hypothesis-satisfiability witness for `OddCirculant.classification`:
`C_7 = Cay(ZMod 7, {1, -1})` satisfies all binder hypotheses simultaneously. -/
theorem classification_nonvacuous :
    ∃ (p : ℕ) (_ : NeZero p) (_ : 3 ≤ p) (S : Finset (ZMod p))
      (_ : (0 : ZMod p) ∉ S) (_ : OddCirculant.Sym S)
      (_ : (circulantGraph (S : Set (ZMod p))).Connected) (_ : ℕ), True :=
  ⟨7, ⟨by decide⟩, by omega, {1, -1},
    (pair_conn (show (1 : ZMod 7) ≠ 0 by decide)).1,
    (pair_conn (show (1 : ZMod 7) ≠ 0 by decide)).2,
    circulantGraph_connected_of_isUnit_mem isUnit_one (Finset.mem_insert_self _ _),
    3, trivial⟩

/-- Concrete odd-cycle calibration check for `OddCirculant.classification`:
`C_7 = Cay(ZMod 7, {1, -1})` has exact odd metamour period `k = 3 = μ(7)`. -/
theorem sanity_classification_cycle7 :
    ∃ (p : ℕ) (_ : NeZero p) (S : Finset (ZMod p)) (k : ℕ),
      3 ≤ p ∧ (0 : ZMod p) ∉ S ∧ OddCirculant.Sym S ∧
        (circulantGraph (S : Set (ZMod p))).Connected ∧
        minimalPeriod metamourGraph (circulantGraph (S : Set (ZMod p))) = k ∧
        Odd k ∧ 3 ≤ k := by
  refine ⟨7, ⟨by decide⟩, {1, -1}, 3, by omega, ?_, ?_, ?_, ?_, ⟨1, rfl⟩, le_rfl⟩
  · exact (pair_conn (show (1 : ZMod 7) ≠ 0 by decide)).1
  · exact (pair_conn (show (1 : ZMod 7) ≠ 0 by decide)).2
  · exact circulantGraph_connected_of_isUnit_mem isUnit_one (Finset.mem_insert_self _ _)
  · have hc := pair_conn (show (1 : ZMod 7) ≠ 0 by decide)
    rw [minimalPeriod_metamour_eq hc.1 hc.2]
    exact (isLeast_minimalPeriod_pair (by omega) ⟨3, rfl⟩ isUnit_one).unique
      sanity_isLeast_signedDoublingSet_7

/-- Concrete exceptional-branch calibration check for `OddCirculant.classification`:
`Cay(ZMod 11, {1, -1, 2, -2})` satisfies all hypotheses and has exact odd
metamour period `k = 5`. -/
theorem sanity_classification_square11 :
    ∃ (p : ℕ) (_ : NeZero p) (S : Finset (ZMod p)) (k : ℕ),
      3 ≤ p ∧ (0 : ZMod p) ∉ S ∧ OddCirculant.Sym S ∧
        (circulantGraph (S : Set (ZMod p))).Connected ∧
        minimalPeriod metamourGraph (circulantGraph (S : Set (ZMod p))) = k ∧
        Odd k ∧ 3 ≤ k := by
  refine ⟨11, ⟨by decide⟩, {1, -1, 2 * 1, -(2 * 1)}, 5, by omega,
    (eleven_dilate_conn isUnit_one).1, (eleven_dilate_conn isUnit_one).2,
    eleven_dilate_connected isUnit_one, eleven_dilate_metamour isUnit_one,
    ⟨2, rfl⟩, by omega⟩

/-- Concrete negative-branch calibration check for `OddCirculant.classification`:
`C_6` satisfies all hypotheses and is not periodic under `metamourGraph`. -/
theorem sanity_classification_even6_neg :
    ∃ (p : ℕ) (_ : NeZero p) (S : Finset (ZMod p)) (k : ℕ),
      3 ≤ p ∧ (0 : ZMod p) ∉ S ∧ OddCirculant.Sym S ∧
        (circulantGraph (S : Set (ZMod p))).Connected ∧
        ¬ (minimalPeriod metamourGraph (circulantGraph (S : Set (ZMod p))) = k ∧
          Odd k ∧ 3 ≤ k) := by
  refine ⟨6, ⟨by decide⟩, {1, -1}, 3, by omega, ?_, ?_, ?_, ?_⟩
  · exact (pair_conn (show (1 : ZMod 6) ≠ 0 by decide)).1
  · exact (pair_conn (show (1 : ZMod 6) ≠ 0 by decide)).2
  · exact circulantGraph_connected_of_isUnit_mem isUnit_one (Finset.mem_insert_self _ _)
  · rintro ⟨hper, -, hk3⟩
    have hc := pair_conn (show (1 : ZMod 6) ≠ 0 by decide)
    rw [minimalPeriod_metamour_eq hc.1 hc.2] at hper
    have hmem : ({1, -1} : Finset (ZMod 6)) ∈ periodicPts twoStepSet :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
    exact pair_notMem_periodicPts (Or.inl ⟨by omega, ⟨3, rfl⟩⟩) isUnit_one hmem

end OddCirculant.Sanity
