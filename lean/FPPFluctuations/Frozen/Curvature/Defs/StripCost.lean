module

public import FPPFluctuations.Frozen.Lattice.Defs.CorTime
public import FPPFluctuations.Frozen.Lattice.Defs.CorVtx

/-! Strip endpoint cost from planar.tex, lines 293–305. -/

public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `D_N(i,j) = d(s_i, z_j)` (pl:293–296, `b:D`) in chart `k` (`k = 0`: the strip of pl:293 with the
face verticals deleted; `k = ±1`: the oblique strips of pl:298–303). -/
@[expose] noncomputable def stripCost (k N : ℤ) (ω : Config 1) (i j : ℤ) : ℝ≥0∞ :=
  corTime k 0 N ω (corVtx k 0 i) (corVtx k N j)

end FPPCurvature

end
