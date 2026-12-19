module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.PassageTimeMomentsLeRpowAddSqrtOfSecondDiffGeOfAtomLtHalf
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
public import FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import Mathlib.Probability.Moments.Variance

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **scales.tex Corollary powers (l.107–118; B, R defined l.83–93)** — in the D regime (D-16(1)). If at some
`|t₀| ≤ 1` the second differences satisfy `d_{t₀}(u) ≥ c₀ u^p` for `0 < u ≤ u₀` (`p > 1`), then
with `χ = (p−1)/(2p−1)`, for all `n ≥ 1` and `y = nt ∈ ℤ` with `|t| ≤ 2`:
`sd T(0,(n,nt)) + E T(0,(n,nt)) − n g(t) ≤ C (n^χ + √(n|t − t₀|))` (stated as the variance bound
and the mean bound separately). -/
theorem passageTime_moments_le_rpow_add_sqrt_of_secondDiff_ge_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ p c₀ u₀ : ℝ)
    (ht₀ : |t₀| ≤ 1) (hp : 1 < p) (hc₀ : 0 < c₀) (hu₀ : 0 < u₀)
    (hpow : ∀ u : ℝ, 0 < u → u ≤ u₀ → c₀ * u ^ p ≤ secondDiff μ t₀ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
      evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
          ENNReal.ofReal ((C * ((n : ℝ) ^ ((p - 1) / (2 * p - 1)) +
            Real.sqrt (n * |(y : ℝ) / n - t₀|))) ^ 2) ∧
        (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ≤
          C * ((n : ℝ) ^ ((p - 1) / (2 * p - 1)) + Real.sqrt (n * |(y : ℝ) / n - t₀|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.passageTime_moments_le_rpow_add_sqrt_of_secondDiff_ge_of_atom_lt_half F hexp hatom P hP μ hμ t₀ p c₀ u₀ ht₀ hp hc₀ hu₀ hpow
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
