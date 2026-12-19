module

public import FPPFluctuations.Frozen.Lattice.Defs.CorInStrip
public import FPPFluctuations.Frozen.Lattice.Defs.CorArrivalMin
public import FPPFluctuations.Frozen.Lattice.Defs.CorExit

/-! Optimal total cost in the strip (corridors.tex, line 106). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- `U = min_x (D(x) + V(x))` of corridors.tex l.106, an infimum in `EReal` over the vertices `x`
of the strip `0 ≤ l ≤ N` of chart `k`. -/
@[expose] noncomputable def corBest (k N : ℤ) (S T : Set ℤ) (G H f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) : EReal :=
  ⨅ x : {x : Vertex 1 // corInStrip k 0 N x},
    corArrivalMin k N S T G H c ω x + corExit k N f ω x

end FPPLattice

end
