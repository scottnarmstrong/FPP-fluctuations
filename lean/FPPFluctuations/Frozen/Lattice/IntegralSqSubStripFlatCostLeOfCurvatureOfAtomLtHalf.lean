module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.IntegralSqSubStripFlatCostLeOfCurvatureOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.CorTime
public import Mathlib.Data.EReal.Operations

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **lattice.tex Theorem increments (l.101–106; F defined l.95–99, (C) l.67–70)** — in the D regime (D-16(1)): (W) and the gap
(lattice.tex (gap), l.79–82) are dropped (they hold for every law with an exponential moment and
`ν({τ_*}) < 1/2`). Assume (C) at `|t₀| ≤ 1`: `|g(t₀+u) − g(t₀) − b₀u − a u²| ≤ K |u|^{2+δ}` for
`|u| ≤ r` (`a > 0`, `0 < δ ≤ 1`). Fix `α > 0`, `L > 0`. For large `n`, `|t − t₀| ≤ L n^{−α}` and
`ζ = (ζ₁, ζ₂) ∈ ∂μ(1,t)` (a supporting linear functional of `μ` at `(1,t)`), the flat cost
`F(i) = min_z {d(s_i, (n,z)) − ζ·(n, z − i)}` in the strip `[0,n] × ℝ` with vertical face edges
omitted (`d = corTime 0 0 n`) satisfies `E(F(i) − F(j))² ≤ C |i − j|` for all `i, j ∈ ℤ` (with
`F(i)`, `F(j)` a.s. finite and the square integrable). -/
theorem integral_sq_sub_stripFlatCost_le_of_curvature_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (a b₀ δ K r : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hcurv : ∀ u : ℝ, |u| ≤ r →
      |slopeCost μ (t₀ + u) - slopeCost μ t₀ - b₀ * u - a * u ^ 2| ≤ K * |u| ^ (2 + δ))
    (α L : ℝ) (hα : 0 < α) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t - t₀| ≤ L * (n : ℝ) ^ (-α) →
      ∀ ζ₁ ζ₂ : ℝ, (∀ x y : ℝ, ζ₁ * x + ζ₂ * y ≤ μ.1 (pt2 x y)) →
        ζ₁ + ζ₂ * t = slopeCost μ t →
        let flat : ℤ → Config 1 → EReal := fun i ω =>
          ⨅ z : ℤ, (corTime 0 0 n ω (vtx 0 i) (vtx n z) : EReal) -
            ((ζ₁ * n + ζ₂ * ((z : ℝ) - i) : ℝ) : EReal)
        ∀ i j : ℤ,
          (∀ᵐ ω ∂P, ∃ u v : ℝ, flat i ω = (u : EReal) ∧ flat j ω = (v : EReal)) ∧
          Integrable (fun ω => ((flat i ω).toReal - (flat j ω).toReal) ^ 2) P ∧
          (∫ ω, ((flat i ω).toReal - (flat j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.integral_sq_sub_stripFlatCost_le_of_curvature_of_atom_lt_half F hexp hatom P hP μ hμ t₀ ht₀ a b₀ δ K r ha hδ hδ₁ hr hcurv α L hα hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
