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
# Specification Definitions (`OddCirculant.Defs`)

Defines `OddMetamourPeriodsOfCirculantGraphsCycles.metamourGraph`,
`OddMetamourPeriodsOfCirculantGraphsCycles.signedDoublingSet`, and
`OddCirculant.Sym` verbatim as in `Challenge.lean`.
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

/-- Symmetry of a finite subset of an additive commutative group under negation. -/
def Sym {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ x ∈ A, -x ∈ A

end OddCirculant
