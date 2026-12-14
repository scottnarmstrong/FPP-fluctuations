module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Space.PtNorm
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance FPPLattice
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- Time constants whose slope cost is C², as in landscape.tex lines 779 and 789–790.
The slope cost is defined on the real line, so the derivatives at ±1 are two-sided. -/
abbrev SmoothSlopeCost := {g : PtNorm 1 // ContDiff ℝ 2 (slopeCost g)}

end FPPFluctuations.Landscape

end
