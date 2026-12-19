module

public import Mathlib.Data.PNat.Basic
public import CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 10.2). -/

@[expose] public section

open CurvatureVariance

namespace FPPFluctuations.Landscape

/-- The walks from `u` to `v` whose cost is within `ε b n^{1/3}` of the
passage time (`eq:neargeo`, landscape.tex lines 1107–1110). -/
def IsNearGeodesic (n : ℕ+) (U : LatticeUnits) (w : Config 1) {u v : Vertex 1}
    (ε : ℝ) (p : (latticeGraph 1).Walk u v) : Prop :=
  (walkCost w p : ℝ) ≤ passageTime w u v + ε * U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)

end FPPFluctuations.Landscape

end
