module

public import Mathlib.Data.PNat.Basic
public import CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import FPPFluctuations.Frozen.Landscape.Defs.GridInterp
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 10.2). -/

@[expose] public section

open Set CurvatureVariance

namespace FPPFluctuations.Landscape

/-- The transverse coordinates at the first hits of the successive columns
`u₁, …, v₁`, linearly interpolated, with time rescaled affinely from `[u₁, v₁]` to `[s, t]`
(landscape.tex lines 1114–1115). -/
noncomputable def walkColumnTrace (n : ℕ+) (θ : Slope) (U : LatticeUnits) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (s t : ℝ) : C(Icc s t, ℝ) :=
  let A : ℝ := ((v.1 : ℝ) - u.1) / (t - s)
  (gridInterp ((u.1 : ℝ) - s * A) A (fun m =>
      (p.support.find? (fun z => decide (z.1 = m))).elim 0
        (fun z => (latticeCoordinates n θ U z).1))).restrict (Icc s t)

end FPPFluctuations.Landscape

end
