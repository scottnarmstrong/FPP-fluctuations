module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripCost
public import FPPFluctuations.Frozen.Landscape.Defs.HasTiltedStripMinimum

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The real tilted flat profile at an integer start (landscape.tex lines 783–787). -/
noncomputable def tiltedStripProfile (N : ℕ+) (p : ℝ) (i : ℤ)
    (w : {w : Config 1 // has_tilted_strip_minimum N p i w}) : ℝ :=
  (⨅ j : ℤ, tiltedStripCost N p i j w.1).toReal

end FPPFluctuations.Landscape

end
