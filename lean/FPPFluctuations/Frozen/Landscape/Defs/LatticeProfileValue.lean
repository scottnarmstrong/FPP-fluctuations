module

public import Mathlib.Data.PNat.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 10.1). -/

@[expose] public section

open CurvatureVariance FPPLattice

namespace FPPFluctuations.Landscape

/-- The lattice profile value at the lattice destination `(m, j)`: the best
reward from the column-zero sites `(0, i)`, which carry `f (i / (a n^{2/3}))`
(`eq:latticeprofile`, landscape.tex lines 1090–1095). The supremum is the real `iSup`; it is
finite almost surely for large `n` (line 1102). -/
noncomputable def latticeProfileValue (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (f : C(ℝ, ℝ)) (w : Config 1) (m j : ℤ) : ℝ :=
  ⨆ i : ℤ, f (i / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) +
    latticeReward n g θ U w (vtx 0 i) (vtx m j)

end FPPFluctuations.Landscape

end
