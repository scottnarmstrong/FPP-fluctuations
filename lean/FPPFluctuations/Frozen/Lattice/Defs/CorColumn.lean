module

public import FPPFluctuations.Frozen.Lattice.Defs.Vtx

/-! An integer chart or restricted-walk definition from corridors.tex, lines 558–570. -/

public section

namespace FPPLattice

open CurvatureVariance

@[expose] def corColumn (k : ℤ) (x : Vertex 1) : ℤ := x.1 + k * x.2 0

end FPPLattice

end
