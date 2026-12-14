module

public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest

/-! Rounding the current cut length to a whole number of layers (ls:990). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

/-- The layer count of the multiple of the layer width nearest to `nt`,
choosing the upper multiple at a tie. -/
noncomputable def currentCutLayers (n : ℕ+) (t : Set.Ioi (0 : ℝ)) : ℕ :=
  ⌊(n : ℕ) * (t : ℝ) / (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ 19 + 1 / 2⌋₊

end FPPFluctuations.Landscape.Lattice
