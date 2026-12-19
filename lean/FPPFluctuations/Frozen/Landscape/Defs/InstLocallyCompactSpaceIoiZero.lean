module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Landscape campaign frozen instance (D-32, landscape.tex Corollary 10.1). -/

@[expose] public section

open Set

namespace FPPFluctuations.Landscape

/-- Positive times form an open half-line. -/
@[instance] abbrev instLocallyCompactSpaceIoiZero : LocallyCompactSpace (Ioi (0 : ℝ)) :=
  isOpen_Ioi.locallyCompactSpace

end FPPFluctuations.Landscape

end
