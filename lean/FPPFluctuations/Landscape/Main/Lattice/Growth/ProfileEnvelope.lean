module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Tightness
import FPPFluctuations.Landscape.Main.Lattice.Flattail.Interpolation
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import KPZDirectedLandscape.FieldProbability.Boxes.Coordinates
import KPZDirectedLandscape.FieldProbability.Boxes.Cover
import KPZDirectedLandscape.FieldProbability.Holder.Moment
import Mathlib.Analysis.PSeries

/-! A weighted moment envelope for the flat profile in landscape.tex, line 1057. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private abbrev GrowthInterval := Icc (0 : ℝ) 1

private theorem growth_interval_dist (x y : GrowthInterval) : dist x y ≤ 1 := by
  change dist (x : ℝ) (y : ℝ) ≤ 1
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith only [x.2.1, y.2.2], by linarith only [x.2.2, y.2.1]⟩

private theorem growth_interval_cover (r : ℝ≥0) (hr : 0 < r)
    (hrD : (r : ℝ) ≤ Metric.diam (univ : Set GrowthInterval)) :
    ∃ s : Finset GrowthInterval, (s.card : ℝ) ≤ 4 * (r : ℝ) ^ (-1 : ℝ) ∧
      ∀ x : GrowthInterval, ∃ y ∈ s, dist x y ≤ r := by
  let e (x : GrowthInterval) : Fin 1 → ℝ := fun _ => x
  have he : Isometry e :=
    isometry_realOneCoordinate.comp (isometry_subtype_coe : Isometry ((↑) : GrowthInterval → ℝ))
  have hb (x : GrowthInterval) (i : Fin 1) : |e x i| ≤ 1 :=
    (abs_of_nonneg x.2.1).trans_le x.2.2
  simpa only [mul_one, pow_one, Nat.cast_one] using
    exists_finset_cover_of_isometry_pi e he 1 zero_lt_one hb r hr hrD

private theorem growth_weight_summable {r : ℝ} (hr : 4 < r) :
    Summable (fun k : ℤ => ((1 + |(k : ℝ)|) ^ (r / 4))⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h := (Real.summable_one_div_nat_add_rpow 1 (r / 4)).mpr (by linarith only [hr])
  have h' : Summable (fun k : ℕ => ((1 + |(k : ℝ)|) ^ (r / 4))⁻¹) := by
    apply h.congr
    intro k
    rw [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      abs_of_nonneg (add_nonneg (Nat.cast_nonneg k) zero_le_one : (0 : ℝ) ≤ k + 1), one_div, add_comm]
  exact ⟨by simpa only [Int.cast_natCast] using h',
    by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg] using h'⟩

private theorem growth_lintegral_profile {p : ℝ} (hp : 1 ≤ p) :
    let r : ℝ≥0 := ⟨max p 8, by positivity⟩
    ∀ A : ℝ≥0, ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure C(ℝ, ℝ),
      (∀ᵐ f ∂(μ : Measure C(ℝ, ℝ)), f 0 = 0) →
      (∀ x y : ℝ, (∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (r : ℝ))
        ∂(μ : Measure C(ℝ, ℝ))) ≤ ENNReal.ofReal ((A : ℝ) * dist x y ^ ((r : ℝ) / 2))) →
      ∃ Z : C(ℝ, ℝ) → ℝ, Measurable Z ∧ (∀ f, 0 ≤ Z f) ∧
        (∫⁻ f, ENNReal.ofReal (Z f ^ p) ∂(μ : Measure C(ℝ, ℝ))) ≤ ENNReal.ofReal C ∧
        ∀ᵐ f ∂(μ : Measure C(ℝ, ℝ)), ∀ x : ℝ,
          |f x| ≤ Z f * (1 + |x|) ^ ((3 : ℝ) / 4) := by
  dsimp only
  intro A
  let r : ℝ≥0 := ⟨max p 8, by positivity⟩
  have hr₈ : 8 ≤ (r : ℝ) := le_max_right _ _
  have hr : 0 < (r : ℝ) := (by norm_num : (0 : ℝ) < 8).trans_le hr₈
  have hpr : p ≤ (r : ℝ) := le_max_left _ _
  have hr₄ : 4 < (r : ℝ) := (by norm_num : (4 : ℝ) < 8).trans_le hr₈
  let β : ℝ≥0 := 1 / 4
  obtain ⟨B, hB⟩ := exists_holderSeminormPow_moment_le 4 1 r ((r : ℝ) / 2) β
    (by norm_num) (by norm_num) hr (by linarith only [hr₈]) (by
      refine ⟨by norm_num [β], (lt_div_iff₀ hr).2 ?_⟩
      change 1 / 4 * (r : ℝ) < (r : ℝ) / 2 - 1
      linarith only [hr₈])
  let D := (A : ℝ) + (A : ℝ) * (B (Metric.diam (univ : Set GrowthInterval)) : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let a (k : ℤ) := 1 + |(k : ℝ)|
  have ha (k : ℤ) : 1 ≤ a k := le_add_of_nonneg_right (abs_nonneg _)
  have ha₀ (k : ℤ) : 0 < a k := zero_lt_one.trans_le (ha k)
  let W (k : ℤ) := (a k ^ ((r : ℝ) / 4))⁻¹
  have hW : Summable W := growth_weight_summable hr₄
  have hW₀ (k : ℤ) : 0 ≤ W k := by dsimp [W]; positivity
  let T := 1 + D * ∑' k, W k
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hD (tsum_nonneg hW₀))
  let J := (2 : ℝ) * 2 ^ ((3 : ℝ) / 4)
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J ^ p * T, by positivity, ?_⟩
  intro μ hpin hinc
  let shift (k : ℤ) : C(GrowthInterval, ℝ) :=
    ⟨fun x => (k : ℝ) + x, continuous_const.add continuous_subtype_val⟩
  let restrict (k : ℤ) (f : C(ℝ, ℝ)) := f.comp (shift k)
  have hrestrict (k : ℤ) : Continuous (restrict k) := ContinuousMap.continuous_precomp _
  let point (k : ℤ) (f : C(ℝ, ℝ)) := ENNReal.ofReal (|f k| ^ (r : ℝ))
  let sem (k : ℤ) (f : C(ℝ, ℝ)) := holderSeminormPow r β (restrict k f)
  have hpoint (k : ℤ) : Measurable (point k) :=
    ((((continuous_eval_const (k : ℝ)).abs).rpow_const (fun _ => Or.inr r.coe_nonneg)).measurable).ennreal_ofReal
  have hsem (k : ℤ) : Measurable (sem k) :=
    (measurable_holderSeminormPow r β).comp ((hrestrict k).measurable)
  have hpBound (k : ℤ) : ∫⁻ f, point k f ∂(μ : Measure C(ℝ, ℝ)) ≤
      ENNReal.ofReal ((A : ℝ) * a k ^ ((r : ℝ) / 2)) := by
    have he : point k =ᵐ[(μ : Measure C(ℝ, ℝ))]
        fun f => ENNReal.ofReal (dist (f k) (f 0) ^ (r : ℝ)) := by
      filter_upwards [hpin] with f hf
      simp only [point, Real.dist_eq, hf, sub_zero]
    rw [lintegral_congr_ae he]
    refine (hinc (k : ℝ) 0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.dist_eq, sub_zero]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  have hsBound (k : ℤ) : ∫⁻ f, sem k f ∂(μ : Measure C(ℝ, ℝ)) ≤
      (A : ℝ≥0∞) * (B (Metric.diam (univ : Set GrowthInterval)) : ℝ≥0∞) := by
    let ν := μ.map (restrict k)
    have hν (x y : GrowthInterval) :
        (∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (r : ℝ)) ∂(ν : Measure C(GrowthInterval, ℝ))) ≤
          ENNReal.ofReal ((A : ℝ) * dist x y ^ ((r : ℝ) / 2)) := by
      change (∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (r : ℝ)) ∂
        (μ : Measure C(ℝ, ℝ)).map (restrict k)) ≤ _
      rw [lintegral_map (by fun_prop) (hrestrict k).measurable]
      have he : dist (shift k x) (shift k y) = dist x y := by
        change dist ((k : ℝ) + x) ((k : ℝ) + y) = dist (x : ℝ) (y : ℝ)
        exact dist_add_left _ _ _
      simpa only [restrict, ContinuousMap.comp_apply, he] using hinc (shift k x) (shift k y)
    have hb := hB GrowthInterval growth_interval_cover A ν hν
    change (∫⁻ f, holderSeminormPow r β f ∂(μ : Measure C(ℝ, ℝ)).map (restrict k)) ≤ _ at hb
    rwa [lintegral_map (measurable_holderSeminormPow r β) (hrestrict k).measurable] at hb
  let V (k : ℤ) (f : C(ℝ, ℝ)) :=
    ENNReal.ofReal ((a k ^ ((3 : ℝ) / 4 * r))⁻¹) * (point k f + sem k f)
  have hV (k : ℤ) : Measurable (V k) := measurable_const.mul ((hpoint k).add (hsem k))
  let Y (f : C(ℝ, ℝ)) := ∑' k, V k f
  have hY : Measurable Y := Measurable.tsum hV
  have hbound : ∫⁻ f, Y f ∂(μ : Measure C(ℝ, ℝ)) ≤ ENNReal.ofReal (D * ∑' k, W k) := by
    rw [lintegral_tsum (fun k => (hV k).aemeasurable),
      ← tsum_mul_left, (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hD (hW₀ k)) (hW.mul_left D))]
    apply ENNReal.tsum_le_tsum
    intro k
    change (∫⁻ f, ENNReal.ofReal ((a k ^ ((3 : ℝ) / 4 * r))⁻¹) *
      (point k + sem k) f ∂(μ : Measure C(ℝ, ℝ))) ≤ _
    rw [lintegral_const_mul _ ((hpoint k).add (hsem k))]
    simp only [Pi.add_apply]
    rw [lintegral_add_left (hpoint k)]
    refine (mul_le_mul_right (add_le_add (hpBound k) (hsBound k)) _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal (p := A),
      ← ENNReal.ofReal_coe_nnreal (p := B (Metric.diam (univ : Set GrowthInterval))),
      ← ENNReal.ofReal_mul A.coe_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have haPow : 1 ≤ a k ^ ((r : ℝ) / 2) := Real.one_le_rpow (ha k) (by positivity)
    have hlocal : (A : ℝ) * a k ^ ((r : ℝ) / 2) +
        (A : ℝ) * (B (Metric.diam (univ : Set GrowthInterval)) : ℝ) ≤
          D * a k ^ ((r : ℝ) / 2) := by
      rw [show D = (A : ℝ) + (A : ℝ) * (B (Metric.diam (univ : Set GrowthInterval)) : ℝ) from rfl, add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right
        (show 0 ≤ (A : ℝ) * (B (Metric.diam (univ : Set GrowthInterval)) : ℝ) by positivity) haPow)
    refine (mul_le_mul_of_nonneg_left hlocal (by positivity)).trans_eq ?_
    dsimp only [W]
    rw [← mul_assoc, mul_comm ((a k ^ ((3 : ℝ) / 4 * ↑r))⁻¹) D, mul_assoc,
      ← Real.rpow_neg (ha₀ k).le, ← Real.rpow_add (ha₀ k), ← Real.rpow_neg (ha₀ k).le]
    congr 2
    ring
  have hfin := ae_lt_top hY (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  let R (f : C(ℝ, ℝ)) := (Y f).toReal ^ ((r : ℝ)⁻¹)
  have hR₀ (f : C(ℝ, ℝ)) : 0 ≤ R f := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let Z (f : C(ℝ, ℝ)) := J * R f
  refine ⟨Z, measurable_const.mul (hY.ennreal_toReal.pow_const _),
    fun f => mul_nonneg hJ.le (hR₀ f), ?_, ?_⟩
  · have hsmall (f : C(ℝ, ℝ)) : (R f) ^ p ≤ 1 + (Y f).toReal := by
      dsimp only [R]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg]
      by_cases hy : (Y f).toReal ≤ 1
      · exact (Real.rpow_le_one ENNReal.toReal_nonneg hy (by positivity)).trans
          (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      · have he : (r : ℝ)⁻¹ * p ≤ 1 := by
          rw [inv_mul_eq_div]
          exact (div_le_one hr).2 hpr
        exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hy) he).trans_eq
          (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ ∫⁻ f, ENNReal.ofReal (J ^ p) * (1 + Y f) ∂(μ : Measure C(ℝ, ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [hfin] with f hf
        rw [show Z f = J * R f from rfl, Real.mul_rpow hJ.le (hR₀ f),
          ENNReal.ofReal_mul (Real.rpow_nonneg hJ.le _)]
        apply mul_le_mul_right
        rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (hsmall f)
      _ ≤ _ := by
        change (∫⁻ f, ENNReal.ofReal (J ^ p) * ((fun _ : C(ℝ, ℝ) => (1 : ℝ≥0∞)) + Y) f ∂(μ : Measure C(ℝ, ℝ))) ≤ _
        rw [lintegral_const_mul _ (measurable_const.add hY)]
        simp only [Pi.add_apply]
        rw [lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
        exact (mul_le_mul_right (add_le_add (le_refl 1) hbound) _).trans_eq
          (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_mul (by positivity)])
  · filter_upwards [hfin] with f hf x
    let k := ⌊x⌋
    let y : GrowthInterval := ⟨x - k, sub_nonneg.mpr (Int.floor_le x),
      sub_le_iff_le_add.mpr (by linarith only [Int.lt_floor_add_one x])⟩
    let o : GrowthInterval := ⟨0, le_rfl, zero_le_one⟩
    have hko : shift k o = (k : ℝ) := add_zero _
    have hkx : shift k y = x := by change (k : ℝ) + (x - k) = x; ring
    let E := R f * a k ^ ((3 : ℝ) / 4)
    have hE : 0 ≤ E := mul_nonneg (hR₀ f) (Real.rpow_nonneg (ha₀ k).le _)
    have hsingle : point k f + sem k f ≤ ENNReal.ofReal (E ^ (r : ℝ)) := by
      have hv : V k f ≤ Y f := ENNReal.le_tsum (f := fun i => V i f) k
      let g := a k ^ ((3 : ℝ) / 4 * r)
      have hg : 0 < g := Real.rpow_pos_of_pos (ha₀ k) _
      have hgf : ENNReal.ofReal g * ENNReal.ofReal g⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hg.le, mul_inv_cancel₀ hg.ne', ENNReal.ofReal_one]
      calc
        _ = ENNReal.ofReal g * V k f := by
          rw [show V k f = ENNReal.ofReal g⁻¹ * (point k f + sem k f) from rfl, ← mul_assoc, hgf, one_mul]
        _ ≤ ENNReal.ofReal g * Y f := mul_le_mul_right hv _
        _ = _ := by
          rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul hg.le]
          congr 1
          dsimp only [E, R, g]
          rw [Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg (ha₀ k).le _),
            ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul (ha₀ k).le,
            inv_mul_cancel₀ hr.ne', Real.rpow_one, mul_comm]
    have hloc {z : ℝ} (hz : 0 ≤ z)
        (hh : ENNReal.ofReal (z ^ (r : ℝ)) ≤ ENNReal.ofReal (E ^ (r : ℝ))) : z ≤ E := by
      by_contra! h
      exact (not_le_of_gt (ENNReal.ofReal_lt_ofReal_iff
        (Real.rpow_pos_of_pos (hE.trans_lt h) _ ) |>.mpr
          (Real.rpow_lt_rpow hE h hr))) hh
    have hkbound : |f k| ≤ E := hloc (abs_nonneg _)
      ((le_add_of_nonneg_right bot_le : point k f ≤ point k f + sem k f).trans hsingle)
    have hxybound : dist (f x) (f k) ≤ E := by
      by_cases hyo : y = o
      · rw [← hkx, hyo, hko, dist_self]
        exact hE
      have he₀ : 0 < dist y o ^ ((β : ℝ) * r) :=
        Real.rpow_pos_of_pos (dist_pos.mpr hyo) _
      have he₁ : dist y o ^ ((β : ℝ) * r) ≤ 1 :=
        Real.rpow_le_one dist_nonneg (growth_interval_dist y o) (by positivity)
      apply hloc dist_nonneg
      calc
        _ ≤ ENNReal.ofReal (dist (f x) (f k) ^ (r : ℝ) / dist y o ^ ((β : ℝ) * r)) :=
          ENNReal.ofReal_le_ofReal (le_div_self (by positivity) he₀ he₁)
        _ ≤ sem k f := by
          unfold sem holderSeminormPow
          simp only [← hkx, ← hko, restrict, ContinuousMap.comp_apply]
          exact le_iSup_of_le y (le_iSup_of_le o (le_iSup (fun _ : y ≠ o => _) hyo))
        _ ≤ _ := (le_add_of_nonneg_left bot_le).trans hsingle
    have hka : a k ≤ 2 * (1 + |x|) := by
      have hflo : |(k : ℝ) - x| ≤ 1 := abs_le.mpr
        ⟨by linarith only [Int.lt_floor_add_one x], by linarith only [Int.floor_le x]⟩
      have hkabs := (abs_sub_abs_le_abs_sub (k : ℝ) x).trans hflo
      dsimp [a]
      linarith only [hkabs, abs_nonneg x]
    calc
      |f x| ≤ |f x - f k| + |f k| := by
        simpa only [sub_add_cancel] using abs_add_le (f x - f k) (f k)
      _ ≤ E + E := add_le_add (by simpa only [Real.dist_eq] using hxybound) hkbound
      _ ≤ _ := by
        dsimp only [E, Z, J]
        have he := Real.rpow_le_rpow (ha₀ k).le hka (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [Real.mul_rpow zero_le_two (by positivity)] at he
        nlinarith only [mul_le_mul_of_nonneg_left he (hR₀ f)]

/-- The sublinear profile envelope with uniformly bounded moments, ls:1057. -/
theorem km4_weighted_flat_growth
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) :
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (n N : ℕ+) (θ : Slope) (v : ℝ), |v| ≤ 5 / 4 → ∀ j : ℤ,
        let q := deriv (slopeCost g.1) v
        let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
        let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
        let f := anchoredFlatPath N q j
          ⟨U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3), mul_pos U.transverse_pos (by positivity)⟩
          ⟨U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3), mul_pos U.height_pos (by positivity)⟩
        ∃ Z : flatProfileLocus N q → ℝ, Measurable Z ∧ (∀ w, 0 ≤ Z w) ∧
          (∫⁻ w, ENNReal.ofReal (Z w ^ p) ∂Q) ≤ ENNReal.ofReal C ∧
          ∀ᵐ w ∂Q, ∀ x : ℝ, |f w x| ≤ Z w * (1 + |x|) ^ ((3 : ℝ) / 4) := by
  intro p hp
  let r := max p 8
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 8).trans_le (le_max_right _ _)
  obtain ⟨lo, hi, hlo, hhi, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let K := Real.sqrt hi / lo
  have hK : 0 < K := div_pos (Real.sqrt_pos.2 hhi) hlo
  obtain ⟨c, B, β, hc, hB, hβ, htail⟩ := km4_flat_profile_tails F P _hU _hP g _hg
  obtain ⟨M, hM⟩ := km4_bpath_moment_of_tail hc hB hβ hr
  let A : ℝ≥0 := M * (K ^ r).toNNReal
  obtain ⟨C, hC, hCbound⟩ := growth_lintegral_profile hp A
  refine ⟨C, hC, ?_⟩
  intro n N θ v hv j
  let q := deriv (slopeCost g.1) v
  let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  let a : Ioi (0 : ℝ) := ⟨U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3),
    mul_pos U.transverse_pos (by positivity)⟩
  let b : Ioi (0 : ℝ) := ⟨U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3),
    mul_pos U.height_pos (by positivity)⟩
  obtain ⟨hL, hfull, _, _⟩ := km4_flat_profile_domain F P _hU _hP g _hg v hv N
  let μ := km4BpathLaw P N q j a b hfull
  have hQ : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
      (hQ ▸ ‹IsProbabilityMeasure P›)
  have hraw (x y : ℝ) :
      (∫⁻ w, ENNReal.ofReal (|flatProfilePath N q w x - flatProfilePath N q w y| ^ r) ∂Q) ≤
        (M : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt |x - y|) ^ r) := by
    by_cases hxy : x = y
    · simp [hxy, Real.zero_rpow hr.ne']
    have hmeas : Measurable (fun w : flatProfileLocus N q =>
        flatProfilePath N q w x - flatProfilePath N q w y) :=
      ((ContinuousMap.measurable_eval x).comp (km4_measurable_flatProfilePath _ _)).sub
        ((ContinuousMap.measurable_eval y).comp (km4_measurable_flatProfilePath _ _))
    exact hM Q _ _ (Real.sqrt_pos.2 (abs_pos.mpr (sub_ne_zero.mpr hxy))) hmeas
      (fun z hz => (htail v hv N z hz).2 x y hxy)
  have hratio : Real.sqrt a / (b : ℝ) ≤ K := by
    let s := ((n : ℕ) : ℝ)
    have hs : 0 < s := by dsimp [s]; positivity
    change Real.sqrt (U.transverse * s ^ (2 / 3 : ℝ)) /
      (U.height * s ^ (1 / 3 : ℝ)) ≤ K
    rw [Real.sqrt_mul U.transverse_pos.le, Real.sqrt_eq_rpow (x := s ^ (2 / 3 : ℝ)),
      ← Real.rpow_mul hs.le, show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by ring,
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hs (1 / 3 : ℝ)).ne']
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hbounds θ).2.1)
      U.height_pos.le).trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hlo (hbounds θ).2.2.1)
  have hinc (x y : ℝ) :
      (∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ r) ∂(μ : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal ((A : ℝ) * dist x y ^ (r / 2)) := by
    refine (km4_bpath_law_increment_moment P N q j a b hfull r hr.le M hraw x y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show (A : ℝ) = (M : ℝ) * K ^ r by
      dsimp only [A]; rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg hK.le _)]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg (Real.sqrt_nonneg _) b.2.le) hratio hr.le) M.coe_nonneg)
      (Real.rpow_nonneg dist_nonneg _)
  obtain ⟨Z, hZ, hZ₀, hmoment, hae⟩ :=
    hCbound μ (km4_bpath_law_pinned P N q j a b hfull) hinc
  let f := anchoredFlatPath N q j a b
  have hf : Measurable f := km4_bpath_measurable_anchored N q j a b
  have hmap : (μ : Measure C(ℝ, ℝ)) = Q.map f := km4_bpath_toMeasure_law P N q j a b hfull
  refine ⟨Z ∘ f, hZ.comp hf, fun w => hZ₀ (f w), ?_, ?_⟩
  · rw [hmap, lintegral_map (hZ.pow_const _ |>.ennreal_ofReal) hf] at hmoment
    exact hmoment
  · rw [hmap] at hae
    exact ae_of_ae_map hf.aemeasurable hae

end FPPFluctuations.Landscape.Lattice
