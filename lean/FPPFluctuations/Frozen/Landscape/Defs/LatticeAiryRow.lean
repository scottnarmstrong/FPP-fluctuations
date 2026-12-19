module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.Space.PtNorm
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits
public import FPPFluctuations.Frozen.Landscape.Defs.GridInterp

/-! Landscape campaign frozen definition (D-27 root `lattice_airy_row_and_one_point_moments`). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance FPPLattice
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The time-constant-centred passage times from the origin to the sites of
column `n`, in height units, interpolated linearly in the scaled transverse coordinate
`y = (j - θ n) / (a n^{2/3})` (landscape.tex lines 136–141). The site
`v_n(y) = (n, ⌊θ n + a n^{2/3} y⌉)` is the nearest lattice site; at lattice values of `y`
the interpolation is exact. -/
noncomputable def latticeAiryRow (n : ℕ+) (g : PtNorm 1) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) : C(ℝ, ℝ) :=
  gridInterp ((θ : ℝ) * (n : ℕ)) (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (fun j => ((passageTime w 0 (vtx (n : ℕ) j) : ℝ) - g.1 (point (vtx (n : ℕ) j))) /
      (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)))

end FPPFluctuations.Landscape

end
