module

public import FPPFluctuations.Frozen.Lattice.Defs.CorWalkIn

/-! An integer chart or restricted-walk definition from corridors.tex, lines 558–570. -/

public section

open Set
open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

@[expose] noncomputable def corTimeIn (A : Set (Edge 1)) (ω : Config 1) (x y : Vertex 1) : ℝ≥0∞ :=
  ⨅ (p : (latticeGraph 1).Walk x y) (_ : corWalkIn A p), (walkCost ω p : ℝ≥0∞)

end FPPLattice

end
