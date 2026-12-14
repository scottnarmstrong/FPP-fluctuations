module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Lattice.LatticeGraph
public import CurvatureVariance.Statements.Lattice.WalkCost
public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripCost
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Curvature.Defs.StripCost
public import FPPFluctuations.Frozen.Lattice.Defs.CorWalkIn
public import FPPFluctuations.Frozen.Lattice.Defs.CorStripEdges

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- A finite minimum attained by a strip walk at an integer terminal site
(landscape.tex lines 783–787). -/
def has_tilted_strip_minimum (N : ℕ+) (p : ℝ) (i : ℤ) (w : Config 1) : Prop :=
  ∃ (j : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (N : ℕ) j)) (a : ℝ),
    corWalkIn (corStripEdges 0 0 (N : ℕ)) γ ∧
    (walkCost w γ : ℝ≥0∞) = stripCost 0 (N : ℕ) w i j ∧
    tiltedStripCost N p i j w = (a : EReal) ∧
    ∀ l : ℤ, (a : EReal) ≤ tiltedStripCost N p i l w

end FPPFluctuations.Landscape

end
