module

public import Mathlib.Data.EReal.Basic
public import FPPFluctuations.Frozen.Lattice.Defs.CorVtx
public import FPPFluctuations.Frozen.Lattice.Defs.CorTime

/-! Exit cost to the terminal face (corridors.tex, line 106). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The exit cost `V(x) = min_{j ∈ ℤ} {d(x, z_j) + F(j)}` of corridors.tex l.106, in `EReal`, with
terminal points `z_j = corVtx k N j` on the face `l = N` and terminal cost `f = F`. -/
@[expose] noncomputable def corExit (k N : ℤ) (f : ℤ → ℝ) (ω : Config 1) (x : Vertex 1) : EReal :=
  ⨅ j : ℤ, (corTime k 0 N ω x (corVtx k N j) : EReal) + (f j : EReal)

end FPPLattice

end
