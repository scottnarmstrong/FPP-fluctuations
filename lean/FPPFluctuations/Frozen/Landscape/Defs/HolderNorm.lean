module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The sum of the sup norm and the Hölder seminorm on a unit interval, allowing an infinite
seminorm (landscape.tex lines 195–200). -/
noncomputable def holderNorm (γ : ℝ) (k : ℤ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  let I := Icc (k : ℝ) (k + 1)
  (⨆ x : I, ENNReal.ofReal |f x|) +
    ⨆ x : I, ⨆ y : I, ⨆ _ : x ≠ y, ENNReal.ofReal (|f x - f y| / |(x : ℝ) - y| ^ γ)

end FPPFluctuations.Landscape

end
