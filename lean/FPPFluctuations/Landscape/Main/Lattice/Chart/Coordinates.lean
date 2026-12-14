module

public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost

/-! The transverse coordinate of the lattice characteristic chart (ls:770–774). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance

/-- The signed transverse displacement from the characteristic line of slope `θ`. -/
def transverseOffset (θ : ℝ) (z : Vertex 1) : ℝ := (z.2 0 : ℝ) - θ * z.1

end FPPFluctuations.Landscape.Lattice
