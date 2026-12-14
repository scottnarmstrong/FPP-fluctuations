module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import FPPFluctuations.Frozen.Curvature.Defs.StripCost

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The tilted cost at an integer terminal site (landscape.tex lines 783–787).
Chart zero deletes the two vertical faces. Unreachable sites have cost +∞. -/
noncomputable def tiltedStripCost (N : ℕ+) (p : ℝ) (i j : ℤ) (w : Config 1) : EReal :=
  (stripCost 0 (N : ℕ) w i j).toEReal - ((p * ((j : ℝ) - i) : ℝ) : EReal)

end FPPFluctuations.Landscape

end
