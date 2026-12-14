module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Frozen.Landscape.Defs.IsBackwardValue
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- Brownian invariance and the mean current on the independent product probability space
(landscape.tex lines 214–219). -/
def criterion_brownian (μ : FieldLaw) : Prop :=
  ∃ (ν : ProbabilityMeasure C(ℝ, ℝ)) (d₀ : ℝ), isTwoSidedWienerVar2 ν ∧ 0 < d₀ ∧
    let Q := (μ : Measure Field).prod (ν : Measure C(ℝ, ℝ))
    ∀ (t : ℝ) (ht : 0 < t),
      (∃ H : Field × C(ℝ, ℝ) → C(ℝ, ℝ),
        Measurable H ∧ Q.map H = (ν : Measure C(ℝ, ℝ)) ∧
        ∀ᵐ w ∂Q, ∃ a : ℝ, is_backward_value w.1 w.2 t ht 0 0 a ∧
          ∀ x : ℝ, is_backward_value w.1 w.2 t ht 0 x (H w x + a)) ∧
      ∀ d : ℝ, |d| ≤ d₀ →
        ∃ J : Field × C(ℝ, ℝ) → ℝ, Integrable J Q ∧
          (∀ᵐ w ∂Q, is_backward_value w.1 w.2 t ht d 0 (J w)) ∧
          -(∫ w, J w ∂Q) = t * d ^ 2 / 4

end FPPFluctuations.Landscape

end
