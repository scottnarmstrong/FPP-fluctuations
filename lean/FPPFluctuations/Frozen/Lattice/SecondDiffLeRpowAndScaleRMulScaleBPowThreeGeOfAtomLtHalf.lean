module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.SecondDiffLeRpowAndScaleRMulScaleBPowThreeGeOfAtomLtHalf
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

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **scales.tex Theorem regular (l.595–606)** — in the D regime (D-16(1)). For every
`0 < ε < 1/2` there is `C_ε` with `d_t(u) ≤ C_ε u^{3/2−ε}` (`|t| ≤ 2`, `0 < u ≤ 1`), and `μ` on the
Euclidean unit circle is `C^{1,1/2−ε}`. For every `0 < ρ < 1/3`, all large `n` and `|t| ≤ 2`,
`R(n,t) B(n,t)³ ≥ c n` with `B` formed at exponent `ρ`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.secondDiff_le_rpow_and_scaleR_mul_scaleB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
