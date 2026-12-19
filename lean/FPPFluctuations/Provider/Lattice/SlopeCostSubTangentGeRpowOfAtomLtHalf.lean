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
public import FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import FPPFluctuations.Lattice.PowShape.Finishing
import FPPFluctuations.Lattice.ScRegular.Finishing

/-! Provider for
`FPPLattice.slopeCost_sub_tangent_ge_rpow_of_atom_lt_half`
(power.tex:90-97; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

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
  by
    obtain ⟨p, c, α, C, hp, hc, hα, -, -, hshape, hC1, hdiff, hhold⟩ :=
      pow_shape_of_atom_lt_half F hexp hatom P hP μ hμ
    have hd := (slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)).1
    exact ⟨p, c, α, hp, hc, hα, fun t ht => hd t (by linarith), hshape, hC1, hdiff, C, hhold⟩

end FPPLattice.Provider

end
