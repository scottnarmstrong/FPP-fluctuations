module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology

/-! Landscape campaign frozen instance (D-32, landscape.tex Corollary 10.2). -/

@[expose] public section

open TopologicalSpace

namespace FPPFluctuations.Landscape

/-- The Borel σ-algebra of the Hausdorff metric. -/
@[instance] abbrev instMeasurableSpaceNonemptyCompactsPlane :
    MeasurableSpace (NonemptyCompacts (ℝ × ℝ)) := borel _

end FPPFluctuations.Landscape

end
