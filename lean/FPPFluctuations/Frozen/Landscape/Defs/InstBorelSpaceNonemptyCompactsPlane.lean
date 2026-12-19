module

public import FPPFluctuations.Frozen.Landscape.Defs.InstMeasurableSpaceNonemptyCompactsPlane

/-! Landscape campaign frozen instance (D-32, landscape.tex Corollary 10.2). -/

@[expose] public section

open TopologicalSpace

namespace FPPFluctuations.Landscape

/-- The σ-algebra of `instMeasurableSpaceNonemptyCompactsPlane` is the Borel one. -/
@[instance] abbrev instBorelSpaceNonemptyCompactsPlane :
    BorelSpace (NonemptyCompacts (ℝ × ℝ)) := ⟨rfl⟩

end FPPFluctuations.Landscape

end
