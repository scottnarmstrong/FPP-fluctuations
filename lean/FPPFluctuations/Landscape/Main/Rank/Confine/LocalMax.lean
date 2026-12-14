module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import FPPFluctuations.Landscape.Main.Rank.Confine.GoodEvent
import FPPFluctuations.Landscape.Main.Rank.Confine.SmallTime
import FPPFluctuations.Landscape.Main.Single.Class.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Compact

/-! Compact attainment and the uniform central height comparison in ls:548–553. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem confine_window_data {A γ m L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    {h : C(ℝ, ℝ)} (hh : h ∈ rankBarrierClass A γ m)
    (k : ℤ) (hk : |(k : ℝ)| ≤ L + 3) :
    ∀ x y : Icc (k : ℝ) (k + 1),
      |h x| ≤ A * (5 + L) ^ max m 0 ∧
        |h x - h y| ≤ (A * (5 + L) ^ max m 0) * |(x : ℝ) - y| ^ γ := by
  let B := A * (5 + L) ^ max m 0
  have ham : 0 ≤ max m 0 := le_max_right _ _
  have hB : 0 ≤ B := by positivity
  have hcoeff : A * (1 + |(k : ℝ)|) ^ m ≤ B := by
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc
      _ ≤ (1 + |(k : ℝ)|) ^ max m 0 :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg (k : ℝ)]) (le_max_left _ _)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith only [hk]) ham
  have hpair := (Single.single_holderNorm_le_iff γ k h B hB).mp
    ((hh.2 k).trans (ENNReal.ofReal_le_ofReal hcoeff))
  intro x y
  have hxy := hpair x x y
  constructor
  · exact (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (by positivity))).trans hxy
  · by_cases he : x = y
    · subst y
      simpa only [sub_self, abs_zero] using
        mul_nonneg hB (Real.rpow_nonneg (le_refl (0 : ℝ)) γ)
    have hne : (x : ℝ) ≠ y := fun hxy => he (Subtype.ext hxy)
    have hpow := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) γ
    exact (div_le_iff₀ hpow).mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hxy)

private theorem confine_floor_data (x : ℝ) :
    x ∈ Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) ∧
      |(⌊x⌋ : ℝ)| ≤ |x| + 1 ∧ |(⌊x⌋ : ℝ) + 1| ≤ |x| + 1 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  refine ⟨⟨hlo, hhi.le⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hhi, neg_abs_le x]
  · linarith only [hlo, le_abs_self x]
  · linarith only [hhi, neg_abs_le x]
  · linarith only [hlo, le_abs_self x]

private theorem confine_height {A γ m L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    {h : C(ℝ, ℝ)} (hh : h ∈ rankBarrierClass A γ m) {y : ℝ} (hy : |y| ≤ L + 1) :
    |h y| ≤ A * (5 + L) ^ max m 0 := by
  obtain ⟨hywin, hk, _⟩ := confine_floor_data y
  exact (confine_window_data hA hL hh ⌊y⌋ (by linarith only [hy, hk])
    ⟨y, hywin⟩ ⟨y, hywin⟩).1

private theorem confine_oscillation_ordered {A γ m L r : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hγ : 0 ≤ γ) (hr : r ≤ 1) {h : C(ℝ, ℝ)} (hh : h ∈ rankBarrierClass A γ m)
    {x y : ℝ} (hx : |x| ≤ L + 2) (hxy : x ≤ y) (hdist : y - x ≤ r) :
    |h x - h y| ≤ 2 * (A * (5 + L) ^ max m 0) * r ^ γ := by
  let k := ⌊x⌋
  let B := A * (5 + L) ^ max m 0
  have hB : 0 ≤ B := by positivity
  obtain ⟨hxwin, hk, hk'⟩ := confine_floor_data x
  have hkB : |(k : ℝ)| ≤ L + 3 := by linarith only [hx, hk]
  have hkB' : |((k + 1 : ℤ) : ℝ)| ≤ L + 3 := by
    rw [Int.cast_add, Int.cast_one]
    linarith only [hx, hk']
  have hpair (j : ℤ) (hj : |(j : ℝ)| ≤ L + 3) {a b : ℝ}
      (ha : a ∈ Icc (j : ℝ) (j + 1)) (hb : b ∈ Icc (j : ℝ) (j + 1))
      (hab : |a - b| ≤ r) : |h a - h b| ≤ B * r ^ γ :=
    (confine_window_data hA hL hh j hj ⟨a, ha⟩ ⟨b, hb⟩).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hab hγ) hB)
  rcases le_or_gt y ((k : ℝ) + 1) with hy | hy
  · have hb := hpair k hkB hxwin ⟨hxwin.1.trans hxy, hy⟩
      (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)])
    have hnon := mul_nonneg hB (Real.rpow_nonneg ((sub_nonneg.mpr hxy).trans hdist) γ)
    change |h x - h y| ≤ 2 * B * r ^ γ
    linarith only [hb, hnon]
  · let z := (k : ℝ) + 1
    have hz₁ : z ∈ Icc (k : ℝ) (k + 1) := ⟨by linarith, le_rfl⟩
    have hz₂ : z ∈ Icc ((k + 1 : ℤ) : ℝ) (((k + 1 : ℤ) : ℝ) + 1) := by
      simp only [Int.cast_add, Int.cast_one]
      exact ⟨le_rfl, by linarith⟩
    have hy₂ : y ∈ Icc ((k + 1 : ℤ) : ℝ) (((k + 1 : ℤ) : ℝ) + 1) := by
      simp only [Int.cast_add, Int.cast_one]
      exact ⟨hy.le, by linarith only [hxwin.2, hdist, hr]⟩
    have h₁ := hpair k hkB hxwin hz₁ (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxwin.2)]
      linarith only [hdist, hy.le])
    have h₂ := hpair (k + 1) hkB' hz₂ hy₂ (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.le)]
      linarith only [hdist, hxwin.2])
    have htri := abs_sub_le (h x) (h z) (h y)
    change |h x - h y| ≤ 2 * B * r ^ γ
    linarith only [h₁, h₂, htri]

private theorem confine_spatial_log {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (x : ℝ) :
    Real.log (2 + |x| / t ^ ((2 : ℝ) / 3)) ≤ Real.log (1 / t) + 2 + |x| := by
  have hs : t ≤ t ^ ((2 : ℝ) / 3) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht₁
      (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have h₂ : (2 : ℝ) ≤ 2 / t := (le_div_iff₀ ht).mpr (by linarith only [ht₁])
  have hdiv := add_le_add h₂ (div_le_div_of_nonneg_left (abs_nonneg x) ht hs)
  rw [← add_div] at hdiv
  have hlog := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hdiv
  rw [Real.log_div (by positivity) ht.ne'] at hlog
  have hlog' := Real.log_le_sub_one_of_pos (show 0 < 2 + |x| by positivity)
  have hq : Real.log (1 / t) = -Real.log t := by simp [one_div, Real.log_inv]
  linarith only [hlog, hlog', hq]

private theorem confine_far {A C c t L d r x y : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hc : 0 < c) (ht : 0 < t) (ht₁ : t ≤ 1) (hL : 0 ≤ L)
    (hlog : Real.log (1 / t) ≤ L)
    (hr : r = t ^ ((1 : ℝ) / 4)) (hd : d ≤ 1) (hr₁ : r ≤ 1)
    (henv : 3 * C * t ^ ((1 : ℝ) / 3) * (5 + L) ≤ d / 4)
    {B : ℝ} (hdom : (A + A * C ^ 2 + 2 + B) * t ^ ((1 : ℝ) / 2) ≤ c)
    {h : ℝ → ℝ} (hx : h x ≤ A - x ^ 2 / A) (hy : |h y| ≤ B)
    {F : ℝ → ℝ} (hFy : -r ≤ F y)
    (hFx : F x ≤ C * t ^ ((1 : ℝ) / 3) * (L + Real.log (2 + |x| / t ^ ((2 : ℝ) / 3))) -
      c * |x - y| ^ 2 / t) (hfar : r ≤ |x - y|) :
    h x + F x < h y + F y := by
  have ht13 : t ^ ((1 : ℝ) / 3) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow ht.le ht₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hlogx := confine_spatial_log ht ht₁ x
  have hfield : F x ≤ 1 / 2 + C * |x| - c * |x - y| ^ 2 / t := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show L + Real.log (2 + |x| / t ^ ((2 : ℝ) / 3)) ≤ 3 * (5 + L) + |x| by
        linarith only [hlogx, hlog, hL]) (show 0 ≤ C * t ^ ((1 : ℝ) / 3) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ht13
      (show 0 ≤ C * |x| by positivity)
    linarith only [hFx, h₁, h₂, henv, hd]
  have habs : |x| ^ 2 = x ^ 2 := sq_abs x
  have habsorb : C * |x| ≤ x ^ 2 / A + A * C ^ 2 := by
    have hs := sq_nonneg (|x| - A * C)
    have hle : (C * |x| - A * C ^ 2) * A ≤ x ^ 2 := by
      nlinarith only [hs, habs, sq_nonneg |x|, sq_nonneg (A * C)]
    have := (le_div_iff₀ hA).mpr hle
    linarith only [this]
  have hhalf := Real.rpow_pos_of_pos ht ((1 : ℝ) / 2)
  have hsq : r ^ 2 * t ^ ((1 : ℝ) / 2) = t := by
    rw [hr, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    norm_num
  have hpen : A + A * C ^ 2 + 2 + B ≤ c * |x - y| ^ 2 / t := by
    calc
      _ ≤ c / t ^ ((1 : ℝ) / 2) := (le_div_iff₀ hhalf).mpr hdom
      _ = c * r ^ 2 / t := by
        apply (eq_div_iff ht.ne').2
        calc
          _ = c / t ^ ((1 : ℝ) / 2) * (r ^ 2 * t ^ ((1 : ℝ) / 2)) := by rw [hsq]
          _ = _ := by field_simp [hhalf.ne']
      _ ≤ _ := by gcongr; rw [hr]; positivity
  linarith only [hx, hfield, habsorb, hpen, (abs_le.mp hy).1, hFy, hr₁]

private theorem confine_local_max {A γ m C c t : ℝ} (hA : 0 < A) (hγ : 0 < γ)
    (hC : 0 < C) (hc : 0 < c) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hL₁ : 1 ≤ Real.log (1 / t))
    (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m) (K : Field)
    (hupper : ∀ x y : ℝ, fieldAt K 0 t ht x y ≤
      C * t ^ ((1 : ℝ) / 3) * (Real.log (1 / t) ^ 2 +
        Real.log (2 + |x| / t ^ ((2 : ℝ) / 3))) - c * |x - y| ^ 2 / t)
    (hdiag : ∀ y : ℝ, |y| ≤ Real.log (1 / t) ^ 2 + 1 →
      -t ^ ((1 : ℝ) / 4) ≤ fieldAt K 0 t ht y y)
    (henv : 3 * C * t ^ ((1 : ℝ) / 3) * (5 + Real.log (1 / t) ^ 2) ≤ t ^ (γ / 8) / 4)
    (hosc : (2 * A) * (5 + Real.log (1 / t) ^ 2) ^ max m 0 * t ^ (γ / 4) ≤ t ^ (γ / 8) / 4)
    (hdiag' : t ^ ((1 : ℝ) / 4) ≤ t ^ (γ / 8) / 2)
    (hdom : (A + A * C ^ 2 + 2 + A * (5 + Real.log (1 / t) ^ 2) ^ max m 0) *
      t ^ ((1 : ℝ) / 2) ≤ c)
    (y : ℝ) (hy : |y| ≤ Real.log (1 / t) ^ 2 + 1) :
    ∃ x ∈ Icc (y - t ^ ((1 : ℝ) / 4)) (y + t ^ ((1 : ℝ) / 4)),
      (∀ u : ℝ, h u + fieldAt K 0 t ht u y ≤ h x + fieldAt K 0 t ht x y) ∧
      |h x + fieldAt K 0 t ht x y - h y| ≤ t ^ (γ / 8) / 2 := by
  let L := Real.log (1 / t) ^ 2
  let r := t ^ ((1 : ℝ) / 4)
  let d := t ^ (γ / 8)
  let F (u : ℝ) := h u + fieldAt K 0 t ht u y
  have hL : 0 ≤ L := sq_nonneg _
  have hlog : Real.log (1 / t) ≤ L := by
    nlinarith only [hL₁, sq_nonneg (Real.log (1 / t) - 1)]
  have hr : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow ht.le ht₁ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hd₁ : d ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow ht.le ht₁ (by positivity : 0 ≤ γ / 8)
  have hymem : y ∈ Icc (y - r) (y + r) := ⟨by linarith only [hr], by linarith only [hr]⟩
  have hcont : Continuous F := h.continuous.add
    ((rank_confine_continuous_slice K t ht).comp (continuous_id.prodMk continuous_const))
  obtain ⟨x, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hymem⟩ hcont.continuousOn
  have hyx : F y ≤ F x := hmax hymem
  have hlocal (u : ℝ) (hu : u ∈ Icc (y - r) (y + r)) : F u ≤ h y + d / 2 := by
    have hdist : |u - y| ≤ r := abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have hup : |u| ≤ L + 2 := by
      have htri : |u| ≤ |u - y| + |y| := by
        simpa only [sub_add_cancel] using abs_add_le (u - y) y
      linarith only [htri, hdist, hy, hr₁]
    have hosc' : |h u - h y| ≤ d / 4 := by
      have haux : |h u - h y| ≤ 2 * (A * (5 + L) ^ max m 0) * r ^ γ := by
        rcases le_total u y with huy | hyu
        · exact confine_oscillation_ordered hA.le hL hγ.le hr₁ hh hup huy
            ((le_abs_self _).trans ((abs_sub_comm y u).trans_le hdist))
        · rw [abs_sub_comm]
          exact confine_oscillation_ordered hA.le hL hγ.le hr₁ hh (by linarith only [hy]) hyu
            ((le_abs_self _).trans hdist)
      refine haux.trans ?_
      dsimp only [r, d, L]
      rw [← Real.rpow_mul ht.le, show (1 : ℝ) / 4 * γ = γ / 4 by ring, ← mul_assoc]
      exact hosc
    have hlogu := confine_spatial_log ht ht₁ u
    have hlogbound : L + Real.log (2 + |u| / t ^ ((2 : ℝ) / 3)) ≤ 3 * (5 + L) := by
      linarith only [hlogu, hup, hL, hlog]
    have hprod := mul_le_mul_of_nonneg_left hlogbound
      (show 0 ≤ C * t ^ ((1 : ℝ) / 3) by positivity)
    have hpen : 0 ≤ c * |u - y| ^ 2 / t := by positivity
    have hhuy := le_abs_self (h u - h y)
    dsimp only [F]
    linarith only [hupper u y, hprod, hpen, henv, hosc', hhuy]
  refine ⟨x, hxm, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ Icc (y - r) (y + r)
    · exact hmax hu
    · refine le_of_lt ((confine_far hA hC hc ht ht₁ hL hlog rfl hd₁ hr₁ henv hdom (hh.1 u)
        (F := fun u => fieldAt K 0 t ht u y) (confine_height hA.le hL hh hy) (hdiag y hy) (hupper u y) ?_).trans_le hyx)
      exact le_of_not_ge (fun hdist => hu ⟨by linarith only [(abs_le.mp hdist).1],
        by linarith only [(abs_le.mp hdist).2]⟩)
  · apply abs_le.mpr
    change -(d / 2) ≤ F x - h y ∧ F x - h y ≤ d / 2
    have hdiag_y := hdiag y hy
    change -r ≤ _ at hdiag_y
    dsimp only [F] at hyx
    exact ⟨by linarith only [hdiag_y, hdiag', hyx], by linarith only [hlocal x hxm]⟩

/-- Short-time confinement and height closeness hold simultaneously on the central interval. -/
theorem rank_shortTime_confine (μ : FieldLaw) (hgeom : criterion_geometry μ)
    (A γ m : ℝ) (hA : 1 ≤ A) (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∀ p > (0 : ℝ), ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
      ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ∀ h ∈ rankBarrierClass A γ m,
        let L := Real.log (1 / t) ^ 2
        let r := t ^ ((1 : ℝ) / 4)
        let d := t ^ (γ / 8)
        ∃ E : Set Field, MeasurableSet E ∧
          (μ : Measure Field) Eᶜ ≤ ENNReal.ofReal (C * t ^ p) ∧
          ∀ K ∈ E, ∀ y : ℝ, |y| ≤ L + 1 →
            ∃ x ∈ Icc (y - r) (y + r),
              (∀ u : ℝ, h u + fieldAt K 0 t ht u y ≤ h x + fieldAt K 0 t ht x y) ∧
              |h x + fieldAt K 0 t ht x y - h y| ≤ d / 2 := by
  intro p _hp
  obtain ⟨c, C, D, hc, hC, hD, hgood⟩ := rank_confine_good_event μ hgeom p
  have hApos := zero_lt_one.trans_le hA
  have henv := rank_confine_log_growth (3 * C) 1 (1 / 3) (γ / 8) (1 / 4)
    (by positivity) zero_le_one (by linarith only [hγ₁]) (by norm_num)
  have hosc := rank_confine_log_growth (2 * A) (max m 0) (γ / 4) (γ / 8) (1 / 4)
    (by positivity) (le_max_right _ _) (by linarith only [hγ]) (by norm_num)
  have hdiag := rank_confine_log_growth 1 0 (1 / 4) (γ / 8) (1 / 2)
    zero_le_one le_rfl (by linarith only [hγ₁]) (by norm_num)
  have hdom := rank_confine_log_growth (A + A * C ^ 2 + 2 + A) (max m 0) (1 / 2) 0 c
    (by positivity) (le_max_right _ _) (by norm_num) hc
  have hlog : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1 / t) := by
    simpa only [one_div, Function.comp_apply] using
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop (1 : ℝ)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ht : 0 < t, ∀ h ∈ rankBarrierClass A γ m,
      ∃ E : Set Field, MeasurableSet E ∧ (μ : Measure Field) Eᶜ ≤ ENNReal.ofReal (D * t ^ p) ∧
        ∀ K ∈ E, ∀ y : ℝ, |y| ≤ Real.log (1 / t) ^ 2 + 1 →
          ∃ x ∈ Icc (y - t ^ ((1 : ℝ) / 4)) (y + t ^ ((1 : ℝ) / 4)),
            (∀ u : ℝ, h u + fieldAt K 0 t ht u y ≤ h x + fieldAt K 0 t ht x y) ∧
            |h x + fieldAt K 0 t ht x y - h y| ≤ t ^ (γ / 8) / 2 := by
    filter_upwards [hgood, hlog, henv, hosc, hdiag, hdom, Ioo_mem_nhdsGT zero_lt_one]
      with t hg hl he ho hd hdom ht₁ ht h hh
    obtain ⟨E, hEm, hEp, hE⟩ := hg ht
    refine ⟨E, hEm, hEp, fun K hK => ?_⟩
    obtain ⟨hupper, hdiagK⟩ := hE K hK
    have hw : 1 ≤ (5 + Real.log (1 / t) ^ 2) ^ max m 0 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (by linarith only [sq_nonneg (Real.log (1 / t))] : 1 ≤ 5 + Real.log (1 / t) ^ 2)
        (le_max_right m 0)
    have hdom' : (A + A * C ^ 2 + 2 + A * (5 + Real.log (1 / t) ^ 2) ^ max m 0) *
        t ^ ((1 : ℝ) / 2) ≤ c := by
      simp only [Real.rpow_zero, mul_one] at hdom
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hdom
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (by positivity) hw) le_rfl
    refine confine_local_max hApos hγ hC hc ht ht₁.2.le hl h hh K hupper hdiagK ?_ ?_ ?_ hdom'
    · simpa only [Real.rpow_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, one_mul] using he
    · simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, one_mul] using ho
    · simpa only [Real.rpow_zero, one_mul, div_eq_mul_inv, mul_comm] using hd
  obtain ⟨t₀, ht₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  exact ⟨D, t₀, hD, ht₀, fun t ht hlt => hsmall ⟨ht, hlt⟩ ht⟩

end FPPFluctuations.Landscape.Rank
