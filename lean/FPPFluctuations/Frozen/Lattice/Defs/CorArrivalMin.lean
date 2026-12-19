module

public import FPPFluctuations.Frozen.Lattice.Defs.CorArrival

/-! Earlier of the two arrival costs (corridors.tex, line 105). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- `D(x) = min(A₁(x), A₂(x))` of corridors.tex l.105: family 1 with offers `G` on `S` and no lag,
family 2 with offers `H` on `T` plus the lag `c`. -/
@[expose] noncomputable def corArrivalMin (k N : ℤ) (S T : Set ℤ) (G H : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) : EReal :=
  min (corArrival k N S G 0 ω x) (corArrival k N T H c ω x)

end FPPLattice

end
