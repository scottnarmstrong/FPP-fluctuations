module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.PNat.Basic
public import CurvatureVariance.Statements.Lattice.Vertex
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The characteristic transverse coordinate and the rescaled column time
(landscape.tex lines 112–116). -/
noncomputable def latticeCoordinates (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (u : Vertex 1) : ℝ × ℝ :=
  (((u.2 0 : ℝ) - (θ : ℝ) * u.1) / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)),
    (u.1 : ℝ) / (n : ℕ))

end FPPFluctuations.Landscape

end
