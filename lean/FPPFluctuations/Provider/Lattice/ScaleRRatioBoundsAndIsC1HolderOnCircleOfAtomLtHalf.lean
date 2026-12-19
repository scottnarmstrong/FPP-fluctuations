module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
import FPPFluctuations.Lattice.IntConnectFin

/-! Provider for
`FPPLattice.scaleR_ratio_bounds_and_isC1HolderOnCircle_of_atom_lt_half`
(intrinsic.tex:118-125; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

theorem scaleR_ratio_bounds_and_isC1HolderOnCircle_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ ((1 : ℝ) / 10) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ (s / r) ^ ((1 : ℝ) / 2) * scaleR μ r t ∧
          c * s ^ ((1 : ℝ) / 4) ≤ scaleR μ s t) ∧
      IsC1HolderOnCircle μ (1 / 2) :=
  by
    obtain ⟨hC1, c, hc, h⟩ := int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ
    refine ⟨c, hc, fun t ht r s hr hrs => ?_, hC1⟩
    obtain ⟨h1, h2, h3⟩ := h t ht r s hr hrs
    refine ⟨h1, ?_, h3⟩
    rwa [← Real.sqrt_eq_rpow]

end FPPLattice.Provider

end
