module

public import FPPFluctuations.Frozen.Lattice.Defs.CorColumn
public import FPPFluctuations.Frozen.Lattice.Defs.CorInStrip

/-! An integer chart or restricted-walk definition from corridors.tex, lines 558–570. -/

public section

open Set

namespace FPPLattice

open CurvatureVariance

@[expose] def corStripEdges (k a b : ℤ) : Set (Edge 1) :=
  {e | (∀ x ∈ (e : Sym2 (Vertex 1)), corInStrip k a b x) ∧
    ¬ ∃ l ∈ ({a,b} : Set ℤ), ∀ x ∈ (e : Sym2 (Vertex 1)), corColumn k x = l}

end FPPLattice

end
