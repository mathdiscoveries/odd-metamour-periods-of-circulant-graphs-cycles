/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Palomar Challenge: Odd Metamour Periods of Connected Labelled Circulant Graphs

Standalone Lean 4 + Mathlib (`v4.35.0`) specification (definitions verbatim as
in `OddCirculant/Defs.lean`, matched by `Solution.lean` via `comparator.json`).
By design of the Palomar Comparator interface, the compared theorem in
`Challenge.lean` intentionally holds a `sorry` placeholder; `Solution.lean` and
the `OddCirculant` library prove `OddCirculant.classification` unconditionally
for every `p ≥ 3` with zero `sorry`, zero `native_decide`, and standard axioms
only.
-/

@[expose] public section

namespace OddMetamourPeriodsOfCirculantGraphsCycles

/-- The metamour graph (2-distance graph) `M(G)` of a simple graph `G`: same
vertex set, and `x ~ y` exactly when the graph distance from `x` to `y` in `G`
is `2`. `SimpleGraph.edist` is `⊤` for unreachable pairs, so such pairs are
never joined. `fromRel` adds `x ≠ y` and symmetrises; both are already implied
by `edist = 2`. -/
def metamourGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => G.edist x y = 2

/-- The exponents `j ≥ 1` with `2 ^ j ≡ 1` or `2 ^ j ≡ -1 (mod n)`, as
congruences of integers. The signed doubling order `μ(n)` is the least element
of this set, so "`k = μ(n)`" is written `IsLeast (signedDoublingSet n) k`. -/
def signedDoublingSet (n : ℕ) : Set ℕ :=
  {j : ℕ | 0 < j ∧ (2 ^ j ≡ 1 [ZMOD n] ∨ 2 ^ j ≡ -1 [ZMOD n])}

end OddMetamourPeriodsOfCirculantGraphsCycles

namespace OddCirculant

open SimpleGraph Function OddMetamourPeriodsOfCirculantGraphsCycles

/-- Symmetry of a finite subset of an additive commutative group under negation. -/
def Sym {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ x ∈ A, -x ∈ A

variable {p : ℕ} [NeZero p]

/-- Classification of odd minimal periods `k ≥ 3` of connected labelled
circulant graphs on `ZMod p` (`p ≥ 3`) under the metamour (2-distance) graph
operator: an exact odd period `k ≥ 3` occurs if and only if either `p` is odd,
`S = {d, -d}` for a unit `d`, and `k` is the signed doubling order `μ(p)`, or
`p = 11`, `S = {d, -d, 2d, -2d}` for a unit `d`, and `k = 5`. -/
theorem classification
    (size : 3 ≤ p) (S : Finset (ZMod p)) (hz : (0 : ZMod p) ∉ S) (sym : Sym S)
    (conn : (circulantGraph (S : Set (ZMod p))).Connected) (k : ℕ) :
    (minimalPeriod metamourGraph (circulantGraph (S : Set (ZMod p))) = k ∧
      Odd k ∧ 3 ≤ k) ↔
    ((∃ d : ZMod p, IsUnit d ∧ S = {d,-d}) ∧ Odd p ∧
      IsLeast (signedDoublingSet p) k ∧ Odd k ∧ 3 ≤ k) ∨
    (p = 11 ∧ (∃ d : ZMod p, IsUnit d ∧ S = {d,-d,2*d,-(2*d)}) ∧ k = 5) := by
  sorry

end OddCirculant
