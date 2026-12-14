module

public import KPZDirectedLandscape.Frozen.Defs.R4up

/-! Positive-gap boxes for the uniform lattice estimates. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape Set

/-- Space and time bounds for a pair of endpoints with a positive time gap. -/
def latticeBox (R T δ : ℝ) : Set R4up :=
  {z | |z.1.1| ≤ R ∧ |z.1.2.2.1| ≤ R ∧ |z.1.2.1| ≤ T ∧
    |z.1.2.2.2| ≤ T ∧ δ ≤ z.1.2.2.2 - z.1.2.1}

end FPPFluctuations.Landscape.Lattice
