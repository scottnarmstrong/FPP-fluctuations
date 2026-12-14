module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import FPPFluctuations.Frozen.Landscape.Defs.HolderNorm
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZDirectedLandscape.Frozen.Defs.FieldAt

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The upper and lower tails and local Hölder norm growth
(landscape.tex lines 187–200). -/
def criterion_geometry (μ : FieldLaw) : Prop :=
  (∃ c C ω κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ω ∧ 1 < κ ∧
    ∀ (t : ℝ) (ht : 0 < t) (a v : ℝ), 1 ≤ v →
      (μ : Measure Field) {K | ∃ (q : ℝ) (hq : 0 < q), q ≤ t ∧
          ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
            v * t ^ ((1 : ℝ) / 3) < fieldAt K 0 q hq x y + c * |x - y| ^ 2 / t}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ κ)) ∧
      (μ : Measure Field) {K | ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)),
          fieldAt K 0 t ht x x < -v * t ^ ((1 : ℝ) / 3)}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ ω))) ∧
  ∃ γ m : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (x δ T : ℝ), 0 < δ → δ < T →
    ∀ᵐ K ∂(μ : Measure Field), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (t : ℝ) (ht : 0 < t), δ ≤ t → t ≤ T → ∀ k : ℤ,
        holderNorm γ k (fieldAt K 0 t ht x) ≤ ENNReal.ofReal (A * (1 + |(k : ℝ)|) ^ m)

end FPPFluctuations.Landscape

end
