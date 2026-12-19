module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.IsNearGeodesic

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 10.2). -/

@[expose] public section

open Set CurvatureVariance TopologicalSpace

namespace FPPFluctuations.Landscape

/-- `G_n`: the union of the scaled vertex sets of all near-geodesic walks,
as a nonempty compact set when it is finite (almost surely, line 1111); a fixed junk
point otherwise. -/
noncomputable def nearGeodesicSet (n : ℕ+) (θ : Slope) (U : LatticeUnits) (w : Config 1)
    (u v : Vertex 1) (ε : ℝ) : NonemptyCompacts (ℝ × ℝ) := by
  classical
  let S : Set (ℝ × ℝ) := {q | ∃ p : (latticeGraph 1).Walk u v,
    IsNearGeodesic n U w ε p ∧ ∃ z ∈ p.support, latticeCoordinates n θ U z = q}
  exact if h : S.Finite ∧ S.Nonempty then ⟨⟨S, h.1.isCompact⟩, h.2⟩
    else ⟨⟨{(0, 0)}, isCompact_singleton⟩, singleton_nonempty _⟩

end FPPFluctuations.Landscape

end
