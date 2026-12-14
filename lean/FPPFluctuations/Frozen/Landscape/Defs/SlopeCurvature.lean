module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter FPPLattice
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The second derivative of the time-constant chart (landscape.tex lines 789–790). -/
noncomputable def slopeCurvature (g : SmoothSlopeCost) (θ : Slope) : ℝ :=
  iteratedDeriv 2 (slopeCost g.1) θ

end FPPFluctuations.Landscape

end
