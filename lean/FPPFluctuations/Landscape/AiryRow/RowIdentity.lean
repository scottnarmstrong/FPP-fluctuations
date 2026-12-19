module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeAiryRow
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import KPZDirectedLandscape.Frozen.Defs.FieldRow
public import FPPFluctuations.Landscape.Main.Lattice.Interp.Spatial
import FPPFluctuations.Landscape.Main.Lattice.Interp.Temporal

/-! The time-constant-centred lattice row is minus the row of the interpolated field from the
origin, plus a deterministic centering (landscape.tex lines 118–146). -/

public section

namespace FPPFluctuations.Landscape.AiryRow

open CurvatureVariance FPPLattice KPZDirectedLandscape FPPFluctuations.Landscape.Lattice
open scoped BigOperators

/-- The interpolated difference between the tangent cost and the time constant. -/
@[expose] noncomputable def airyRowCentering (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) : C(ℝ, ℝ) :=
  gridInterp ((θ : ℝ) * (n : ℕ)) (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (fun j => (tangentCost g θ (vtx (n : ℕ) j) - g.1.1 (point (vtx (n : ℕ) j))) /
      (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)))

/-- Interpolation on the line is the finite mixture over one mesh cell. -/
theorem airyRow_gridInterp_apply (c A : ℝ) (r : ℤ → ℝ) (y : ℝ) :
    gridInterp c A r y =
      ∑ j ∈ km4GridCell (c + A * y), linearGridWeight j (c + A * y) * r j := by
  change (∑ᶠ j : ℤ, linearGridWeight j (c + A * y) * r j) = _
  exact finsum_eq_sum_of_support_subset _
    (fun j hj => km4_grid_weight_support (left_ne_zero_of_mul hj))

private theorem sum_gridCell_int (k : ℤ) (r : ℤ → ℝ) :
    ∑ j ∈ km4GridCell (k : ℝ), linearGridWeight j (k : ℝ) * r j = r k := by
  rw [km4GridCell, Int.floor_intCast, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [linearGridWeight]

/-- Interpolation is exact at lattice sites. -/
theorem airyRow_gridInterp_node {c A : ℝ} (r : ℤ → ℝ) {y : ℝ} {k : ℤ} (h : c + A * y = k) :
    gridInterp c A r y = r k := by
  rw [airyRow_gridInterp_apply, h, sum_gridCell_int]

private theorem gridMix_apply {Ω : Type*} (f : ℤ → Ω → ℝ) (x : ℝ) (w : Ω) :
    km4GridMix f x w = ∑ j ∈ km4GridCell x, linearGridWeight j x * f j w := by
  simp only [km4GridMix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The field row started at the origin interpolates the rewards on column `n`. -/
theorem airyRow_fieldRow_latticeField (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) :
    fieldRow 0 1 zero_lt_one 0 (latticeField n g θ U w) =
      gridInterp ((θ : ℝ) * (n : ℕ)) (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
        (fun j => latticeReward n g θ U w 0 (vtx (n : ℕ) j)) := by
  ext y
  have h := congrFun (km4_interp_field_eq n g θ U ⟨(0, 0, y, 1), zero_lt_one⟩) w
  dsimp only at h
  have h₀ : ((n : ℕ) : ℝ) * 0 = ((0 : ℤ) : ℝ) := by simp
  have h₁ : ((n : ℕ) : ℝ) * 1 = (((n : ℕ) : ℤ) : ℝ) := by simp
  have h₂ : U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * 0 + (θ : ℝ) * ((0 : ℤ) : ℝ) =
      ((0 : ℤ) : ℝ) := by simp
  simp only [km4EndpointMix, gridMix_apply, h₀, h₁, sum_gridCell_int, h₂] at h
  refine h.trans ?_
  rw [airyRow_gridInterp_apply, add_comm ((θ : ℝ) * _)]
  rfl

/-- The centred lattice row is minus the field row plus the deterministic centering. -/
theorem airyRow_eq_neg_fieldRow_add (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) :
    latticeAiryRow n g.1 θ U w =
      -fieldRow 0 1 zero_lt_one 0 (latticeField n g θ U w) + airyRowCentering n g θ U := by
  rw [airyRow_fieldRow_latticeField]
  ext y
  rw [ContinuousMap.add_apply, ContinuousMap.neg_apply, latticeAiryRow, airyRowCentering,
    airyRow_gridInterp_apply, airyRow_gridInterp_apply, airyRow_gridInterp_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latticeReward, sub_zero]
  ring

end FPPFluctuations.Landscape.AiryRow

end
