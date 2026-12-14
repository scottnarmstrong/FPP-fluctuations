module

public import FPPFluctuations.Frozen.Landscape.Defs.LinearGridWeight
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Group.MinMax

/-! Estimates for linear interpolation on one coordinate of the grid (ls:926). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory
open scoped ENNReal NNReal BigOperators

/-- The two integer nodes of a unit mesh cell. -/
noncomputable def km4GridCell (x : ℝ) : Finset ℤ := {⌊x⌋, ⌊x⌋ + 1}

theorem km4_grid_cell_dist {x : ℝ} {i : ℤ} (hi : i ∈ km4GridCell x) :
    |(i : ℝ) - x| ≤ 1 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  · rcases Finset.mem_singleton.mp hi with rfl
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ (⌊x⌋ : ℝ) + 1 - x)]
    linarith

theorem km4_grid_weight_support {x : ℝ} {i : ℤ} (hi : linearGridWeight i x ≠ 0) :
    i ∈ km4GridCell x := by
  by_contra hn
  have hc : i < ⌊x⌋ ∨ ⌊x⌋ + 1 < i := by
    simp only [km4GridCell, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    omega
  apply hi
  apply max_eq_left
  apply sub_nonpos.mpr
  rcases hc with h | h
  · have hh : (i : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show i + 1 ≤ ⌊x⌋ by omega)
    exact (by linarith only [hh, Int.floor_le x] : 1 ≤ x - (i : ℝ)).trans (le_abs_self _)
  · have hh : (⌊x⌋ : ℝ) + 2 ≤ i := by exact_mod_cast (show ⌊x⌋ + 2 ≤ i by omega)
    exact (by linarith only [hh, Int.lt_floor_add_one x] : 1 ≤ -(x - (i : ℝ))).trans (neg_le_abs _)

theorem km4_grid_weight_sum (x : ℝ) :
    ∑ i ∈ km4GridCell x, linearGridWeight i x = 1 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  rw [km4GridCell, Finset.sum_insert (by simp), Finset.sum_singleton]
  unfold linearGridWeight
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonpos (by linarith),
    max_eq_right (by linarith : 0 ≤ 1 - (x - (⌊x⌋ : ℝ))),
    max_eq_right (by linarith : 0 ≤ 1 - -(x - ((⌊x⌋ : ℝ) + 1)))]
  ring

private theorem grid_weight_diff (i : ℤ) (x y : ℝ) :
    |linearGridWeight i x - linearGridWeight i y| ≤ |x - y| := by
  unfold linearGridWeight
  refine ((abs_max_sub_max_le_max 0 (1 - |x - (i : ℝ)|) 0 (1 - |y - (i : ℝ)|)).trans ?_)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
    show 1 - |x - (i : ℝ)| - (1 - |y - (i : ℝ)|) = |y - (i : ℝ)| - |x - (i : ℝ)| by ring,
    abs_sub_comm |y - (i : ℝ)|]
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - (i : ℝ)) (y - (i : ℝ))

/-- Linear interpolation with values in a space of real random variables. -/
noncomputable def km4GridMix {Ω : Type*} (f : ℤ → Ω → ℝ) (x : ℝ) : Ω → ℝ :=
  ∑ i ∈ km4GridCell x, linearGridWeight i x • f i

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

theorem km4_grid_mix_measurable {f : ℤ → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (x : ℝ) :
    Measurable (km4GridMix f x) := by
  have he : km4GridMix f x = fun w => ∑ i ∈ km4GridCell x, linearGridWeight i x * f i w := by
    funext w
    simp only [km4GridMix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Finset.measurable_sum (km4GridCell x) (fun i _ => (hf i).const_mul (linearGridWeight i x))

theorem km4_grid_mix_norm {f : ℤ → Ω → ℝ} {x : ℝ} {B : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ i ∈ km4GridCell x, eLpNorm (f i) p μ ≤ B) :
    eLpNorm (km4GridMix f x) p μ ≤ B := by
  refine (eLpNorm_sum_le hp).trans ?_
  have hw (i : ℤ) : 0 ≤ linearGridWeight i x := le_max_left 0 _
  simp_rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hw _)]
  calc
    _ ≤ ∑ i ∈ km4GridCell x, ENNReal.ofReal (linearGridWeight i x) * B :=
      Finset.sum_le_sum fun i hi => mul_le_mul_right (h i hi) _
    _ = B := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
        km4_grid_weight_sum, ENNReal.ofReal_one, one_mul]

omit [MeasurableSpace Ω] in
theorem km4_grid_mix_sub {f g : ℤ → Ω → ℝ} (x : ℝ) :
    km4GridMix f x - km4GridMix g x = km4GridMix (fun i => f i - g i) x := by
  simp only [km4GridMix, smul_sub, Finset.sum_sub_distrib]

omit [MeasurableSpace Ω] in
private theorem grid_mix_shift (f : ℤ → Ω → ℝ) (x : ℝ) (v : Ω → ℝ)
    {s : Finset ℤ} (hs : km4GridCell x ⊆ s) :
    km4GridMix f x - v = ∑ i ∈ s, linearGridWeight i x • (f i - v) := by
  rw [← Finset.sum_subset hs (fun i _ hi => by
    rw [show linearGridWeight i x = 0 from not_ne_iff.mp (mt km4_grid_weight_support hi), zero_smul])]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, km4_grid_weight_sum, one_smul]
  rfl

/-- Compare two mixtures by pairing every node with every node in the other cell. -/
theorem km4_grid_mix_pair {f g : ℤ → Ω → ℝ} {x y : ℝ} {B : ℝ≥0∞}
    (hp : 1 ≤ p)
    (h : ∀ i ∈ km4GridCell x, ∀ j ∈ km4GridCell y, eLpNorm (f i - g j) p μ ≤ B) :
    eLpNorm (km4GridMix f x - km4GridMix g y) p μ ≤ B := by
  have he (i : ℤ) : f i - km4GridMix g y = km4GridMix (fun j => f i - g j) y := by
    rw [← km4_grid_mix_sub]
    simp [km4GridMix, ← Finset.sum_smul, km4_grid_weight_sum]
  have hx : km4GridMix f x - km4GridMix g y =
      km4GridMix (fun i => f i - km4GridMix g y) x :=
    grid_mix_shift f x _ Finset.Subset.rfl
  rw [hx]
  exact km4_grid_mix_norm hp fun i hi => by
    rw [he]
    exact km4_grid_mix_norm hp (h i hi)

private theorem grid_mix_near {f : ℤ → Ω → ℝ} {x y : ℝ} {B : ℝ≥0∞}
    (hp : 1 ≤ p)
    (h : ∀ i ∈ km4GridCell x ∪ km4GridCell y, eLpNorm (f i - f ⌊x⌋) p μ ≤ B) :
    eLpNorm (km4GridMix f x - km4GridMix f y) p μ ≤ ENNReal.ofReal (4 * |x - y|) * B := by
  classical
  let s := km4GridCell x ∪ km4GridCell y
  let v := f ⌊x⌋
  have hx := grid_mix_shift f x v (s := s) Finset.subset_union_left
  have hy := grid_mix_shift f y v (s := s) Finset.subset_union_right
  have he : km4GridMix f x - km4GridMix f y =
      ∑ i ∈ s, (linearGridWeight i x - linearGridWeight i y) • (f i - v) := by
    rw [← sub_sub_sub_cancel_right _ _ v, hx, hy, ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [he]
  refine (eLpNorm_sum_le hp).trans ?_
  simp_rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal |x - y| * B := Finset.sum_le_sum fun i hi =>
      mul_le_mul' (ENNReal.ofReal_le_ofReal (grid_weight_diff i x y)) (h i hi)
    _ = (s.card : ℝ≥0∞) * (ENNReal.ofReal |x - y| * B) := by simp
    _ ≤ 4 * (ENNReal.ofReal |x - y| * B) := by
      gcongr
      exact_mod_cast (Finset.card_union_le _ _).trans (by
        have hc (z : ℝ) : (km4GridCell z).card = 2 := by simp [km4GridCell]
        simp [hc])
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]

/-- A grid Hölder bound extends to its piecewise linear interpolation. Only the two
cells containing the arguments are used. -/
theorem km4_grid_mix_holder {f : ℤ → Ω → ℝ} {x y α K : ℝ}
    (hp : 1 ≤ p) (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hK : 0 ≤ K)
    (h : ∀ i ∈ km4GridCell x ∪ km4GridCell y, ∀ j ∈ km4GridCell x ∪ km4GridCell y,
      eLpNorm (f i - f j) p μ ≤ ENNReal.ofReal (K * |(i : ℝ) - j| ^ α)) :
    eLpNorm (km4GridMix f x - km4GridMix f y) p μ ≤
      ENNReal.ofReal (12 * K * |x - y| ^ α) := by
  have hab (i j : ℤ) :
      |(i : ℝ) - j| ≤ |(i : ℝ) - x| + |x - y| + |(j : ℝ) - y| := by
    calc
      _ ≤ |(i : ℝ) - x| + |x - j| := abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm (j : ℝ) y]; linarith only [abs_sub_le x y (j : ℝ)]
  have scale : (3 : ℝ) ^ α ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα₁
  by_cases hd : 1 ≤ |x - y|
  · apply km4_grid_mix_pair hp
    intro i hi j hj
    refine (h i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj)).trans ?_
    have hb : |(i : ℝ) - j| ≤ 3 * |x - y| := by
      linarith only [hab i j, km4_grid_cell_dist hi, km4_grid_cell_dist hj, hd]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ K * (3 * |x - y|) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hb hα) hK
      _ = K * ((3 : ℝ) ^ α * |x - y| ^ α) := by rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
      _ ≤ _ := by
        have hn := mul_nonneg hK (Real.rpow_nonneg (abs_nonneg (x - y)) α)
        nlinarith only [mul_le_mul_of_nonneg_right scale hn, hn]
  · have hx : ⌊x⌋ ∈ km4GridCell x := Finset.mem_insert_self _ _
    have hb (i : ℤ) (hi : i ∈ km4GridCell x ∪ km4GridCell y) :
        |(i : ℝ) - (⌊x⌋ : ℝ)| ≤ 3 := by
      rcases Finset.mem_union.mp hi with hi | hi
      · linarith only [abs_sub_le (i : ℝ) x (⌊x⌋ : ℝ), km4_grid_cell_dist hi,
          km4_grid_cell_dist hx, abs_sub_comm x (⌊x⌋ : ℝ)]
      · rw [abs_sub_comm]
        linarith only [hab ⌊x⌋ i, km4_grid_cell_dist hx, km4_grid_cell_dist hi, lt_of_not_ge hd]
    refine (grid_mix_near hp (B := ENNReal.ofReal (K * 3)) (fun i hi => ?_)).trans ?_
    · exact (h i hi _ (Finset.mem_union_left _ hx)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg _) (hb i hi) hα).trans scale) hK))
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : |x - y| ≤ |x - y| ^ α := by
        rcases eq_or_lt_of_le (abs_nonneg (x - y)) with he | he
        · rw [← he]
          exact Real.rpow_nonneg (le_refl 0) _
        · calc
            _ = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he (le_of_not_ge hd) hα₁
      nlinarith only [mul_le_mul_of_nonneg_left hh hK]

theorem km4_interp_moment_iff {p : ℝ≥0} (hp : 0 < p) {f : Ω → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) :
    (∫⁻ w, ENNReal.ofReal (|f w| ^ (p : ℝ)) ∂μ) ≤ ENNReal.ofReal (B ^ (p : ℝ)) ↔
      eLpNorm f p μ ≤ ENNReal.ofReal B := by
  have he (w : Ω) : ENNReal.ofReal (|f w| ^ (p : ℝ)) = ‖f w‖ₑ ^ (p : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.coe_nonneg, Real.enorm_eq_ofReal_abs]
  simp_rw [he]
  rw [← eLpNorm_nnreal_pow_eq_lintegral hp.ne' hf.aestronglyMeasurable,
    ← ENNReal.ofReal_rpow_of_nonneg hB p.coe_nonneg,
    ENNReal.rpow_le_rpow_iff (NNReal.coe_pos.mpr hp)]

end FPPFluctuations.Landscape.Lattice
