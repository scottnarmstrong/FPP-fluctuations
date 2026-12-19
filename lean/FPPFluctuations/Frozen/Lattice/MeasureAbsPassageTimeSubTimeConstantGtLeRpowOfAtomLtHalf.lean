module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.MeasureAbsPassageTimeSubTimeConstantGtLeRpowOfAtomLtHalf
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
public import Mathlib.Probability.Moments.Variance

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **power.tex Theorem fluc (l.99–105; the former internal milestone A-L7, D-17)** — in the D
regime (D-16(1)). First (l.100–104): there are `C < ∞` and `ξ > 0` such that for every
`z ∈ ℤ² \ {0}` and `x ≥ 1`, `P(|T(0,z) − μ(z)| > C x² |z|^{1/2−ξ}) ≤ e^{−x}`, and both `sd T(0,z)`
and `E T(0,z) − μ(z)` are at most `C |z|^{1/2−ξ}` (stated as `Var T ≤ (C |z|^{1/2−ξ})²` and
`E T − μ(z) ≤ C |z|^{1/2−ξ}`). Second ("one can take `ξ = 1/(4P−2)` with `P` as in Theorem
shape", l.104): for every `p ≥ 2` and `c > 0` such that `g(t+v) − g(t) − g'(t)v ≥ c|v|^p` for
`|t|, |v| ≤ 1` (inequality (ineq) of Theorem shape, l.91–94), the same three bounds hold with
`ξ = 1/(4p − 2)` and a constant `C` that may depend on `p` and `c`. -/
theorem measure_abs_passageTime_sub_timeConstant_gt_le_rpow_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    (∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ∀ z : Vertex 1, z ≠ 0 →
      (∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 2 - ξ) <
            |(passageTime ω 0 z : ℝ) - μ.1 (point z)|} ≤ ENNReal.ofReal (Real.exp (-x))) ∧
      evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
        ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - ξ)) ^ 2) ∧
      (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.1 (point z) ≤
        C * ‖point z‖ ^ ((1 : ℝ) / 2 - ξ)) ∧
    ∀ p c : ℝ, 2 ≤ p → 0 < c →
      (∀ t : ℝ, |t| ≤ 1 → ∀ v : ℝ, |v| ≤ 1 →
        c * |v| ^ p ≤ slopeCost μ (t + v) - slopeCost μ t - deriv (slopeCost μ) t * v) →
      ∃ C : ℝ, 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
        (∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) <
              |(passageTime ω 0 z : ℝ) - μ.1 (point z)|} ≤ ENNReal.ofReal (Real.exp (-x))) ∧
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))) ^ 2) ∧
        (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.1 (point z) ≤
          C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.measure_abs_passageTime_sub_timeConstant_gt_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
