module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The positive transverse and height units (landscape.tex lines 863–873). -/
structure LatticeUnits where
  transverse : ℝ
  height : ℝ
  transverse_pos : 0 < transverse
  height_pos : 0 < height

end FPPFluctuations.Landscape

end
