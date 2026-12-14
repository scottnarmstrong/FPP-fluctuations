module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The allowed range of the fixed strip exponent (landscape.tex lines 821–825). -/
abbrev ProbeExponent := Set.Ioo (0 : ℝ) (1 / 100)

end FPPFluctuations.Landscape

end
