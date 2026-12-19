module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleB
public import FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
import FPPFluctuations.Lattice.ScRegular.Finishing
import FPPFluctuations.Lattice.ScForce.Finishing
import FPPFluctuations.Lattice.ScScale.Testing

/-! Provider for
`FPPLattice.secondDiff_le_rpow_and_scaleR_mul_scaleB_pow_three_ge_of_atom_lt_half`
(scales.tex:595-606; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

theorem secondDiff_le_rpow_and_scaleR_mul_scaleB_pow_three_ge_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
        secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
      IsC1HolderOnCircle μ (1 / 2 - ε)) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
        c * n ≤ scaleR μ n t * scaleB μ ρ n t ^ 3 :=
  by
    refine ⟨fun ε hε hε' => ⟨secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ ε hε hε',
      isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ ε hε hε'⟩, fun ρ hρ hρ' => ?_⟩
    have hB : ∀ s t : ℝ, scaleB μ ρ s t = envelopeB μ ρ 1 s t := fun s t => by
      simp only [scaleB, envelopeB, scaleRA_one]
    simp only [hB]
    exact scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'

end FPPLattice.Provider

end
