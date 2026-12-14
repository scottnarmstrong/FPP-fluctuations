module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The variables accessible from a given departure point (landscape.tex lines 202–205). -/
abbrev LocalIndices {N : ℕ} (z : Fin N → ℝ) (x radius : ℝ) :=
  {i : Fin N // |z i - x| ≤ radius}

end FPPFluctuations.Landscape

end
