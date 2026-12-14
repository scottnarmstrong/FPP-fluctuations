module

public import FPPFluctuations.Frozen.Lattice.Defs.CorColumn

/-! An integer chart or restricted-walk definition from corridors.tex, lines 558–570. -/

public section

namespace FPPLattice

open CurvatureVariance

@[expose] def corInStrip (k a b : ℤ) (x : Vertex 1) : Prop :=
  a ≤ corColumn k x ∧ corColumn k x ≤ b

end FPPLattice

end
