module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.DerivSlopeCostIncrementsComparableOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import Mathlib.Analysis.Calculus.Deriv.Basic

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **regularity.tex Theorem main, doubling sentence (l.114)** — in the D regime (D-16(1)).
The slope chart `g = slopeCost μ` is differentiable with continuous derivative, and the measure
`σ = dg'` gives comparable (and positive) masses to adjacent intervals `[t-u, t]`, `[t, t+u]`
of equal length inside `[-3/2, 3/2]`: `σ([a,b]) = g'(b) - g'(a)` since `g'` is continuous. -/
theorem deriv_slopeCost_increments_comparable_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
        0 < deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ∧
        0 < deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ∧
        deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ≤
          C * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) ∧
        deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ≤
          C * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.deriv_slopeCost_increments_comparable_of_atom_lt_half F hexp hatom P hP μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
