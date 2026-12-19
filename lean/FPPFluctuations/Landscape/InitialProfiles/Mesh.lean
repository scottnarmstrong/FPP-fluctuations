module

public import FPPFluctuations.Landscape.InitialProfiles.Moduli
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
import FPPFluctuations.Landscape.InitialProfiles.Measurability
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values

/-! Comparison of the lattice supremum with the continuous one on compact sets: the starts are
restricted to a mesh and the destination is interpolated (landscape.tex lines 1090–1102). -/

public section

open Set Filter CurvatureVariance FPPLattice
open scoped Topology BigOperators

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice

private theorem grid_average_close {v : ℤ → ℝ} {x b e : ℝ}
    (h : ∀ i ∈ km4GridCell x, |v i - b| ≤ e) :
    |∑ i ∈ km4GridCell x, linearGridWeight i x * v i - b| ≤ e := by
  have hw (i : ℤ) : 0 ≤ linearGridWeight i x := le_max_left 0 _
  calc
    _ = |∑ i ∈ km4GridCell x, linearGridWeight i x * (v i - b)| := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, km4_grid_weight_sum, one_mul]
    _ ≤ ∑ i ∈ km4GridCell x, linearGridWeight i x * e := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h i hi) (hw i)
    _ = e := by rw [← Finset.sum_mul, km4_grid_weight_sum, one_mul]

private theorem exists_inner_mesh {a x : ℝ} (ha : 0 < a) :
    ∃ i : ℤ, |(i : ℝ) / a| ≤ |x| ∧ |x - i / a| ≤ 1 / a := by
  have hdiv (i : ℤ) : x - (i : ℝ) / a = (a * x - i) / a := by field_simp
  rcases le_total 0 x with hx | hx
  · have hax : 0 ≤ a * x := mul_nonneg ha.le hx
    have h₁ := Int.floor_le (a * x)
    have h₂ := Int.lt_floor_add_one (a * x)
    have h₀ : (0 : ℝ) ≤ ⌊a * x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hax
    refine ⟨⌊a * x⌋, ?_, ?_⟩
    · rw [abs_of_nonneg (div_nonneg h₀ ha.le), abs_of_nonneg hx, div_le_iff₀ ha, mul_comm x]
      exact h₁
    · rw [hdiv, abs_div, abs_of_pos ha, abs_of_nonneg (by linarith only [h₁])]
      exact div_le_div_of_nonneg_right (by linarith only [h₂]) ha.le
  · have hax : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hx
    have h₁ := Int.le_ceil (a * x)
    have h₂ := Int.ceil_lt_add_one (a * x)
    have h₀ : (⌈a * x⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using hax)
    refine ⟨⌈a * x⌉, ?_, ?_⟩
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h₀ ha.le), abs_of_nonpos hx,
        neg_le_neg_iff, le_div_iff₀ ha, mul_comm x]
      exact h₁
    · rw [hdiv, abs_div, abs_of_pos ha, abs_of_nonpos (by linarith only [h₁])]
      exact div_le_div_of_nonneg_right (by linarith only [h₂]) ha.le

/-- The rescaled destination of the lattice site `(m, j)`. -/
noncomputable def latticeDestination (n : ℕ+) (θ : Slope) (U : LatticeUnits) (m j : ℤ)
    (hm : 0 < m) : ℝ × Ioi (0 : ℝ) :=
  ((latticeCoordinates n θ U (vtx m j)).1, ⟨(m : ℝ) / (n : ℕ), by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    change (0 : ℝ) < _
    positivity⟩)

theorem latticeDestination_fst (n : ℕ+) (θ : Slope) (U : LatticeUnits) (m j : ℤ)
    (hm : 0 < m) : (latticeDestination n θ U m j hm).1 =
      ((j : ℝ) - (θ : ℝ) * m) / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
  unfold latticeDestination
  rfl

theorem latticeDestination_snd (n : ℕ+) (θ : Slope) (U : LatticeUnits) (m j : ℤ)
    (hm : 0 < m) : ((latticeDestination n θ U m j hm).2 : ℝ) = (m : ℝ) / (n : ℕ) := by
  unfold latticeDestination
  rfl

theorem start_coordinate (n : ℕ+) (θ : Slope) (U : LatticeUnits) (i : ℤ) :
    (latticeCoordinates n θ U (vtx 0 i)).1 =
      (i : ℝ) / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
  change ((i : ℝ) - (θ : ℝ) * ((0 : ℤ) : ℝ)) / _ = _
  simp

/-- The objective of the interpolated field is exact at lattice starts and destinations. -/
theorem objective_at_sites (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (f : C(ℝ, ℝ)) (w : Config 1) (i m j : ℤ) (hm : 0 < m) :
    profileObjective f (latticeField n g θ U w) (latticeDestination n θ U m j hm)
        (i / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) =
      f (i / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) +
        latticeReward n g θ U w (vtx 0 i) (vtx m j) := by
  rw [← km4_field_at_lattice_pair n g θ U w (vtx 0 i) (vtx m j) hm]
  unfold profileObjective fieldAt latticePairPoint
  congr 2
  apply Subtype.ext
  refine Prod.ext (start_coordinate n θ U i).symm (Prod.ext ?_ rfl)
  change (0 : ℝ) = ((0 : ℤ) : ℝ) / _
  simp

/-- If the starts outside `[-R, R]` lose and the objective has small oscillation on one mesh
cell, the lattice profile is close to the truncated supremum of the interpolated field. -/
theorem latticeProfile_close (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (f : C(ℝ, ℝ)) (w : Config 1) {M δ T R ρ η : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hρ₁ : ρ ≤ 1) (hρδ : ρ ≤ δ / 2)
    (hmesh : 1 / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) < ρ)
    (htime : 1 / ((n : ℕ) : ℝ) < ρ)
    (hstart : ∀ i m j : ℤ, ∀ hm : 0 < m,
      latticeDestination n θ U m j hm ∈ profileBox (M + 1) (δ / 2) (T + 1) →
      R < |(i : ℝ) / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))| →
      profileObjective f (latticeField n g θ U w) (latticeDestination n θ U m j hm)
          (i / (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) ≤
        profileObjective f (latticeField n g θ U w) (latticeDestination n θ U m j hm) 0)
    (hdest : ∀ p ∈ profileBox (M + 1) (δ / 2) (T + 1),
      ∀ q ∈ profileBox (M + 1) (δ / 2) (T + 1), |p.1 - q.1| < ρ → |(p.2 : ℝ) - q.2| < ρ →
        |truncProfile f R (latticeField n g θ U w) p -
          truncProfile f R (latticeField n g θ U w) q| < η)
    (hobj : ∀ p ∈ profileBox (M + 1) (δ / 2) (T + 1), ∀ x x', |x| ≤ R → |x'| ≤ R →
      |x - x'| < ρ → |profileObjective f (latticeField n g θ U w) p x -
        profileObjective f (latticeField n g θ U w) p x'| < η) :
    ∀ p ∈ profileBox M δ T,
      |latticeProfile n g θ U f w p - truncProfile f R (latticeField n g θ U w) p| ≤
        η + η := by
  let K := latticeField n g θ U w
  let N := ((n : ℕ) : ℝ)
  let a := U.transverse * N ^ ((2 : ℝ) / 3)
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hN _)
  have hvalue (m j : ℤ) (hm : 0 < m)
      (hq : latticeDestination n θ U m j hm ∈ profileBox (M + 1) (δ / 2) (T + 1)) :
      |latticeProfileValue n g θ U f w m j -
        truncProfile f R K (latticeDestination n θ U m j hm)| ≤ η := by
    let q := latticeDestination n θ U m j hm
    have hterm (i : ℤ) : f (i / a) + latticeReward n g θ U w (vtx 0 i) (vtx m j) ≤
        truncProfile f R K q := by
      rw [← objective_at_sites n g θ U f w i m j hm]
      by_cases hi : |(i : ℝ) / a| ≤ R
      · exact le_truncProfile f K q hi
      · exact (hstart i m j hm hq (not_le.mp hi)).trans
          (le_truncProfile f K q (by simpa using hR))
    have hup : latticeProfileValue n g θ U f w m j ≤ truncProfile f R K q := ciSup_le hterm
    obtain ⟨x, hx, he⟩ := exists_truncProfile_eq f K q hR
    obtain ⟨i, hi, hxi⟩ := exists_inner_mesh (x := x) ha
    have hclose := hobj q hq x (i / a) hx (hi.trans hx) (hxi.trans_lt hmesh)
    have hlow : profileObjective f K q (i / a) ≤ latticeProfileValue n g θ U f w m j := by
      refine (objective_at_sites n g θ U f w i m j hm).trans_le ?_
      exact le_ciSup (f := fun i : ℤ => f (i / a) +
        latticeReward n g θ U w (vtx 0 i) (vtx m j)) ⟨_, forall_mem_range.mpr hterm⟩ i
    rw [abs_le]
    have h := (abs_lt.mp hclose).2
    change profileObjective f K q x - _ < η at h
    rw [← he] at h
    constructor
    · linarith only [h, hlow]
    · linarith only [hup, (abs_nonneg _).trans hclose.le]
  rintro p ⟨hy, hlo, hhi⟩
  have hp' : p ∈ profileBox (M + 1) (δ / 2) (T + 1) :=
    ⟨by linarith only [hy], by linarith only [hlo, hδ], by linarith only [hhi]⟩
  rw [latticeProfile_apply]
  refine grid_average_close fun m hm => grid_average_close fun j hj => ?_
  have hm₁ : |(m : ℝ) / N - p.2| < ρ := by
    have h : (m : ℝ) / N - p.2 = (m - N * p.2) / N := by field_simp
    rw [h, abs_div, abs_of_pos hN]
    exact (div_le_div_of_nonneg_right (km4_grid_cell_dist hm) hN.le).trans_lt htime
  have hj₁ : |((j : ℝ) - θ * m) / a - p.1| < ρ := by
    have h : ((j : ℝ) - θ * m) / a - p.1 = (j - (θ * m + a * p.1)) / a := by field_simp; ring
    rw [h, abs_div, abs_of_pos ha]
    exact (div_le_div_of_nonneg_right (km4_grid_cell_dist hj) ha.le).trans_lt hmesh
  have hm₂ := abs_lt.mp hm₁
  have hm₀ : 0 < m := by
    have h : 0 < (m : ℝ) / N := by linarith only [hm₂.1, hlo, hρδ, hδ]
    exact_mod_cast (div_pos_iff_of_pos_right hN).mp h
  have hq : latticeDestination n θ U m j hm₀ ∈ profileBox (M + 1) (δ / 2) (T + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [latticeDestination_fst]
      have h := abs_sub_abs_le_abs_sub (((j : ℝ) - θ * m) / a) p.1
      change |((j : ℝ) - θ * m) / a| ≤ _
      linarith only [h, hj₁, hy, hρ₁]
    · rw [latticeDestination_snd]
      change _ ≤ (m : ℝ) / N
      linarith only [hm₂.1, hlo, hρδ]
    · rw [latticeDestination_snd]
      change (m : ℝ) / N ≤ _
      linarith only [hm₂.2, hhi, hρ₁]
  have h₁ := hvalue m j hm₀ hq
  have h₂ := hdest _ hq p hp' (by rw [latticeDestination_fst]; exact hj₁)
    (by rw [latticeDestination_snd]; exact hm₁)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂.le)

end FPPFluctuations.Landscape.InitialProfiles

end
