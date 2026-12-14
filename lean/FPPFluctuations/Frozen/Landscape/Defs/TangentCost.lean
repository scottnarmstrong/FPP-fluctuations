module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Vertex
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance FPPLattice
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The supporting functional at slope `θ` (landscape.tex lines 112 and 771–773). -/
noncomputable def tangentCost (g : SmoothSlopeCost) (θ : Slope) (z : Vertex 1) : ℝ :=
  slopeCost g.1 θ * z.1 + slopeTilt g θ * ((z.2 0 : ℝ) - (θ : ℝ) * z.1)

end FPPFluctuations.Landscape

end
