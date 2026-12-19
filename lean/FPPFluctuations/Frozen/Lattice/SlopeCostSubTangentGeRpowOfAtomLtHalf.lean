module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.SlopeCostSubTangentGeRpowOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **power.tex Theorem shape (l.90–97)** — in the D regime (D-16(1)). For some `2 ≤ p < ∞` and
`c > 0`: `g(t+v) − g(t) − g'(t) v ≥ c |v|^p` for `|t| ≤ 1`, `|v| ≤ 1` (`g = slopeCost μ`,
differentiable there); and for some `α > 0` both `μ` and its dual norm
`μ*(z) = sup_{μ(v) ≤ 1} z·v` are `C^{1,α}` on the Euclidean unit circle (differentiable away from
`0`, `α`-Hölder derivative on the circle). -/
theorem slopeCost_sub_tangent_ge_rpow_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p c α : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < α ∧
      (∀ t : ℝ, |t| ≤ 1 → DifferentiableAt ℝ (slopeCost μ) t) ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ v : ℝ, |v| ≤ 1 →
        c * |v| ^ p ≤ slopeCost μ (t + v) - slopeCost μ t - deriv (slopeCost μ) t * v) ∧
      IsC1HolderOnCircle μ α ∧
      (∀ z : Pt 1, z ≠ 0 →
        DifferentiableAt ℝ (fun w : Pt 1 => sSup ((fun v : Pt 1 => inner ℝ w v) '' {v | μ.1 v ≤ 1}))
          z) ∧
      ∃ C : ℝ, ∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (fun w : Pt 1 => sSup ((fun v : Pt 1 => inner ℝ w v) '' {v | μ.1 v ≤ 1})) z -
            fderiv ℝ (fun w : Pt 1 => sSup ((fun v : Pt 1 => inner ℝ w v) '' {v | μ.1 v ≤ 1}))
              z'‖ ≤ C * ‖z - z'‖ ^ α :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.slopeCost_sub_tangent_ge_rpow_of_atom_lt_half F hexp hatom P hP μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
