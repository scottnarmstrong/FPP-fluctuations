module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import KPZDirectedLandscape.Frozen.Defs.R4up

/-! Lattice nodes and coordinate errors for the chart in ls:893–897. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance FPPLattice KPZDirectedLandscape

/-- The field-domain point corresponding to a forward lattice pair. -/
noncomputable def latticePairPoint (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (u v : Vertex 1) (h : u.1 < v.1) : R4up :=
  ⟨((latticeCoordinates n θ U u).1, (latticeCoordinates n θ U u).2,
    (latticeCoordinates n θ U v).1, (latticeCoordinates n θ U v).2), by
    change (u.1 : ℝ) / (n : ℕ) < (v.1 : ℝ) / (n : ℕ)
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    exact_mod_cast h⟩

/-- Round the column first, then round the height on that column. -/
noncomputable def roundedLatticeVertex (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (x t : ℝ) : Vertex 1 :=
  let c : ℤ := round (((n : ℕ) : ℝ) * t)
  vtx c (round (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * x + (θ : ℝ) * c))

/-- Each rounded coordinate is within half its mesh spacing. -/
theorem km4_rounded_coordinates (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (x t : ℝ) :
    let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let xy := latticeCoordinates n θ U (roundedLatticeVertex n θ U x t)
    |xy.1 - x| ≤ (1 / 2) / a ∧ |xy.2 - t| ≤ (1 / 2) / (n : ℕ) := by
  let N := ((n : ℕ) : ℝ)
  let a := U.transverse * N ^ ((2 : ℝ) / 3)
  let c := round (N * t)
  let height := a * x + (θ : ℝ) * c
  have hn : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  change |((round height : ℤ) - (θ : ℝ) * c) / a - x| ≤ (1 / 2) / a ∧
    |(c : ℝ) / N - t| ≤ (1 / 2) / N
  constructor
  · have hx : ((round height : ℤ) - (θ : ℝ) * c) / a - x =
        ((round height : ℤ) - height) / a := by
      field_simp [ha.ne']
      dsimp [height]
      ring
    rw [hx, abs_div, abs_of_pos ha, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_sub_round height) ha.le
  · have ht : (c : ℝ) / N - t = ((c : ℝ) - N * t) / N := div_sub' hn.ne'
    rw [ht, abs_div, abs_of_pos hn, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_sub_round (N * t)) hn.le

end FPPFluctuations.Landscape.Lattice

end
