module

public import Mathlib.Data.EReal.Basic
public import FPPFluctuations.Frozen.Lattice.Defs.CorVtx
public import FPPFluctuations.Frozen.Lattice.Defs.CorTime

/-! Arrival cost of one family of starting offers (corridors.tex, lines 102–104). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The arrival cost `A(x) = min_{i ∈ S} {G(i) + c + d(s_i, x)}` of corridors.tex l.103–104, in
`EReal`, where `d = corTime k 0 N` is the passage time in the strip `0 ≤ l ≤ N` of chart `k`
(vertical face edges omitted, l.96) and `s_i = corVtx k 0 i` is the start at height `i` on the
face `l = 0`. `A₁ = corArrival k N S G 0` and `A₂ = corArrival k N T H c`. -/
@[expose] noncomputable def corArrival (k N : ℤ) (S : Set ℤ) (G : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) : EReal :=
  ⨅ i : S, ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) x : EReal)

end FPPLattice

end
