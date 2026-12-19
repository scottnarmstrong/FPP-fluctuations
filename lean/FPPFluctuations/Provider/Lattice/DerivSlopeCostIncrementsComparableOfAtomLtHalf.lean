module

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
import FPPFluctuations.Lattice.RegDouble.Finishing

/-! Provider for
`FPPLattice.deriv_slopeCost_increments_comparable_of_atom_lt_half`
(regularity.tex:107-115; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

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
  by exact FPPLattice.exists_reg_adjacent_deriv_increments_of_atom_lt_half F hexp hatom P hP μ hμ

end FPPLattice.Provider

end
