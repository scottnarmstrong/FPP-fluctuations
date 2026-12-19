module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.MeasureAbsPassageTimeSubGtLeApertureOfBoundsOfAtomLtHalf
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
public import Mathlib.Probability.Moments.Variance

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **aperture.tex Theorem main (l.83–95; hypotheses (W),(G),(S) l.70–82)** — in the D regime (D-16(1)): (W) and the gap (S) of
aperture.tex l.71–81 are dropped (they hold for every law with an exponential moment and
`ν({τ_*}) < 1/2`, as for A-L5D). At a slope `|t₀| ≤ 1` with (G):
`d₀ v² ≤ g(t₀+v) − g(t₀) − b₀ v ≤ D₀ |v|^{1+δ}` (`|v| ≤ r`, `1/2 < δ ≤ 1`): for all `n ≥ 1`,
`y = nt ∈ ℤ` with `|t| ≤ 2` and `x ≥ 1`,
`P(|T(0,(n,nt)) − n g(t)| > C (n^{1/3} x + n^{8/15} |t − t₀|^{3/5} x^{7/10})) ≤ e^{−x}`.
In particular, if `|nt − nt₀| ≤ H n^{2/3}` then `Var T ≤ (C_H n^{1/3})²` and
`0 ≤ E T − n g(t) ≤ C_H n^{1/3}`. -/
theorem measure_abs_passageTime_sub_gt_le_aperture_of_bounds_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
        P {ω | C * ((n : ℝ) ^ ((1 : ℝ) / 3) * x +
              (n : ℝ) ^ ((8 : ℝ) / 15) * |(y : ℝ) / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      ∀ H : ℝ, 0 < H → ∃ C_H : ℝ, 0 < C_H ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
        |(y : ℝ) - n * t₀| ≤ H * (n : ℝ) ^ ((2 : ℝ) / 3) →
        evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
            ENNReal.ofReal ((C_H * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ∧
          0 ≤ (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ∧
          (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ≤
            C_H * (n : ℝ) ^ ((1 : ℝ) / 3) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.measure_abs_passageTime_sub_gt_le_aperture_of_bounds_of_atom_lt_half F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
