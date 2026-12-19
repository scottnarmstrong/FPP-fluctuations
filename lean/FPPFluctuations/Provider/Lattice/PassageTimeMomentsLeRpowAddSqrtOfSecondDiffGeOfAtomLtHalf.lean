module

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
import FPPFluctuations.Lattice.ScPowers.Finishing

/-! Provider for
`FPPLattice.passageTime_moments_le_rpow_add_sqrt_of_secondDiff_ge_of_atom_lt_half`
(scales.tex:107-118; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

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
  by exact FPPLattice.passageTime_moments_le_rpow_of_secondDiff_ge_of_atom_lt_half F hexp hatom P hP
        μ hμ t₀ p c₀ u₀ ht₀ hp hc₀ hu₀ hpow

end FPPLattice.Provider

end
