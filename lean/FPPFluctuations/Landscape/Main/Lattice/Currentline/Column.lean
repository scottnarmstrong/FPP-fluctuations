module

public import FPPFluctuations.Landscape.Main.Lattice.Interp.Spatial
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import FPPFluctuations.Landscape.Main.Lattice.Interp.Temporal

/-! The lattice field between column `0` and column `r` at a lattice start height is the linear
interpolation in the endpoint height of the unrestricted rewards (ls:118–121). -/

public section

open CurvatureVariance FPPLattice FPPCurvature KPZDirectedLandscape

namespace FPPFluctuations.Landscape.Lattice

/-- Grid mixing with real random variables is pointwise linear interpolation. -/
theorem km4_gridMix_apply_eq_linInterp {Ω : Type*} (f : ℤ → Ω → ℝ) (x : ℝ) (w : Ω) :
    km4GridMix f x w = linInterp (fun j => f j w) x := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  rw [km4GridMix, km4GridCell, Finset.sum_apply, Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [Pi.smul_apply, smul_eq_mul, linearGridWeight, linInterp]
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonpos (by linarith),
    max_eq_right (by linarith : 0 ≤ 1 - (x - (⌊x⌋ : ℝ))),
    max_eq_right (by linarith : 0 ≤ 1 - -(x - ((⌊x⌋ : ℝ) + 1)))]
  ring

/-- The field from a lattice start on column `0` to time `r / n`, as a function of the scaled
endpoint coordinate `y`, interpolates the rewards to column `r` at the height `a y + θ r`. -/
theorem km4_fieldAt_strip_column (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) (r : ℕ+) (i : ℤ) (y : ℝ) (h : (0 : ℝ) < ((r : ℕ) : ℝ) / (n : ℕ)) :
    fieldAt (latticeField n g θ U w) 0 (((r : ℕ) : ℝ) / (n : ℕ)) h
        ((i : ℝ) / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) y =
      linInterp (fun k => latticeReward n g θ U w (vtx 0 i) (vtx (r : ℕ) k))
        (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * y + (θ : ℝ) * (r : ℕ)) := by
  let N := ((n : ℕ) : ℝ)
  let a := U.transverse * N ^ ((2 : ℝ) / 3)
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hN _)
  let z : R4up := ⟨((i : ℝ) / a, 0, y, ((r : ℕ) : ℝ) / N), h⟩
  have hf := congrFun (km4_interp_field_eq n g θ U z) w
  change latticeField n g θ U w z = _
  rw [hf]
  have hs : N * z.1.2.1 = ((0 : ℤ) : ℝ) := by simp [z]
  have ht : N * z.1.2.2.2 = (((r : ℕ) : ℤ) : ℝ) := by
    change N * (((r : ℕ) : ℝ) / N) = _
    rw [mul_div_cancel₀ _ hN.ne']
    simp
  have hx : a * z.1.1 + (θ : ℝ) * ((0 : ℤ) : ℝ) = ((i : ℤ) : ℝ) := by
    change a * ((i : ℝ) / a) + _ = _
    rw [mul_div_cancel₀ _ ha.ne']
    simp
  change km4EndpointMix θ a (N * z.1.2.1) z.1.1 _ w = _
  rw [hs, km4EndpointMix, km4_gridMix_apply_eq_linInterp, linInterp_intCast,
    km4_gridMix_apply_eq_linInterp, hx, linInterp_intCast]
  change km4EndpointMix θ a (N * z.1.2.2.2) y _ w = _
  rw [ht, km4EndpointMix, km4_gridMix_apply_eq_linInterp, linInterp_intCast,
    km4_gridMix_apply_eq_linInterp]
  simp only [Int.cast_natCast]
  rfl

end FPPFluctuations.Landscape.Lattice
