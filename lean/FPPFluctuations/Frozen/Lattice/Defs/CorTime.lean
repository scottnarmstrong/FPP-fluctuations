module

public import FPPFluctuations.Frozen.Lattice.Defs.CorStripEdges
public import FPPFluctuations.Frozen.Lattice.Defs.CorTimeIn

/-! An integer chart or restricted-walk definition from corridors.tex, lines 558–570. -/

public section

open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

@[expose] noncomputable def corTime (k a b : ℤ) (ω : Config 1) (x y : Vertex 1) : ℝ≥0∞ :=
  corTimeIn (corStripEdges k a b) ω x y

end FPPLattice

end
