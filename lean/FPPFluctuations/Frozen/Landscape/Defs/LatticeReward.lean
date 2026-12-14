module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.PNat.Basic
public import CurvatureVariance.Statements.Lattice.Vertex
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Lattice.PassageTime
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The normalized tangent reward at a pair of lattice sites (landscape.tex lines 112–121).
The unrestricted passage time gives the same formula for any neighboring stencil pair. -/
noncomputable def latticeReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) (u v : Vertex 1) : ℝ :=
  (tangentCost g θ (v - u) - (passageTime w u v : ℝ)) /
    (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))

end FPPFluctuations.Landscape

end
