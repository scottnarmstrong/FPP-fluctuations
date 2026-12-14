module

public import FPPFluctuations.Frozen.Lattice.Defs.Vtx

/-! An integer chart or restricted-walk definition from corridors.tex, lines 558–570. -/

public section

namespace FPPLattice

open CurvatureVariance

@[expose] def corVtx (k l j : ℤ) : Vertex 1 := vtx (l - k * j) j

end FPPLattice

end
