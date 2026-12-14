module

public import FPPFluctuations.Frozen.Lattice.Defs.Vtx

/-! An integer chart or restricted-walk definition from corridors.tex, lines 558–570. -/

public section

open Set

namespace FPPLattice

open CurvatureVariance

@[expose] def corWalkIn (A : Set (Edge 1)) {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) : Prop :=
  ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ A

end FPPLattice

end
