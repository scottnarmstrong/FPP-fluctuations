module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.MeasureAbsPassageTimeSubGtLeScaleBOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleB
public import Mathlib.Probability.Moments.Variance

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **scales.tex Theorem main (l.94–105; B defined l.90–92)** — in the D regime (D-16(1)). For fixed `0 < ρ < 1/2`,
all `n ≥ 1`, `y = nt ∈ ℤ` with `|t| ≤ 2` and `x ≥ 1`:
`P(|T(0,(n,nt)) − n g(t)| > C x² B(n,t)) ≤ e^{−x}`; in particular `sd T + (E T − n g(t)) ≤ C B(n,t)`
(stated as `Var T ≤ (C B)²` and `E T − n g(t) ≤ C B`), and `B(n,t) = o(√n)` uniformly in
`|t| ≤ 2`. -/
theorem measure_abs_passageTime_sub_gt_le_scaleB_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * scaleB μ ρ n ((y : ℝ) / n) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
        evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
            ENNReal.ofReal ((C * scaleB μ ρ n ((y : ℝ) / n)) ^ 2) ∧
          (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ≤
            C * scaleB μ ρ n ((y : ℝ) / n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
        scaleB μ ρ n t ≤ ε * Real.sqrt n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.measure_abs_passageTime_sub_gt_le_scaleB_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
