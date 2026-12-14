module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import FPPFluctuations.Frozen.Landscape.Defs.HasTiltedStripMinimum

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The locus on which both tilted profiles have real attained minima
(landscape.tex lines 783–787, 843–849 and 860). -/
def stripPairLocus (N : ℕ+) (p : ℝ) (j : ℤ) : Set (Config 1) :=
  {w | has_tilted_strip_minimum N p 0 w ∧ has_tilted_strip_minimum N p j w}

end FPPFluctuations.Landscape

end
