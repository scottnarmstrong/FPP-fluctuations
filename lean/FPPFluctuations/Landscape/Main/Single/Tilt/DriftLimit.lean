module

public import FPPFluctuations.Landscape.Main.Single.Tilt.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import FPPFluctuations.Landscape.Main.Single.Positive.Geometry
import FPPFluctuations.Landscape.Main.Single.BrownianTail.Parabola
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Uniform integrability and localization of the clipped drift objectives (ls:374). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem tilt_negative_diagonal_bound (μ : FieldLaw) (hμ : criterion_geometry μ)
    (t : ℝ) (ht : 0 < t) :
    ∃ L : Field → ℝ, Integrable L (μ : Measure Field) ∧
      ∀ K, 0 ≤ L K ∧ -L K ≤ fieldAt K 0 t ht 0 0 := by
  obtain ⟨⟨c, C, ω, _, hc, hC, hω, _, htail⟩, _⟩ := hμ
  let s := t ^ ((1 : ℝ) / 3)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  let X (K : Field) := max 0 (-fieldAt K 0 t ht 0 0 / s - 1)
  have hX : Measurable X := measurable_const.max
    ((((ContinuousMap.measurable_eval (⟨(0, 0, 0, t), ht⟩ : R4up)).neg.div_const s).sub_const 1))
  have hX0 : 0 ≤ᵐ[(μ : Measure Field)] X := Eventually.of_forall fun _ => le_max_left _ _
  have hG : IntegrableOn (fun v : ℝ => C * Real.exp (-c * v ^ ω)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := ω) (s := 0)
      (b := c) (by norm_num) hω hc
    exact (by simpa only [Real.rpow_zero, one_mul] using h : IntegrableOn
      (fun v : ℝ => Real.exp (-c * v ^ ω)) (Ioi 0)).const_mul C
  have hgfin : (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-c * v ^ ω))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ =>
      mul_nonneg hC.le (Real.exp_nonneg _))).mp hG.hasFiniteIntegral
  have hi : Integrable X (μ : Measure Field) := by
    refine ⟨hX.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hX0).2 ?_⟩
    rw [lintegral_eq_lintegral_meas_lt _ hX0 hX.aemeasurable]
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hgfin
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    refine (measure_mono ?_).trans ((htail t ht 0 (v + 1) (by linarith)).2.trans ?_)
    · intro K hK
      change v < X K at hK
      have hh := (lt_max_iff.mp hK).resolve_left (not_lt.mpr hv0.le)
      have hd := (lt_div_iff₀ hs).mp (show v + 1 < -fieldAt K 0 t ht 0 0 / s by
        linarith only [hh])
      exact ⟨0, ⟨le_rfl, by positivity⟩, by linarith only [hd]⟩
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Real.rpow_le_rpow hv0.le
          (le_add_of_nonneg_right zero_le_one) hω.le) (neg_nonpos.mpr hc.le))) hC.le)
  refine ⟨fun K => s * (1 + X K), ((integrable_const 1).add hi).const_mul s, fun K => ?_⟩
  have h0 : 0 ≤ X K := le_max_left _ _
  have h1 : -fieldAt K 0 t ht 0 0 / s - 1 ≤ X K := le_max_right _ _
  have hd := (div_le_iff₀ hs).mp (show -fieldAt K 0 t ht 0 0 / s ≤ 1 + X K by
    linarith only [h1])
  exact ⟨by positivity, by linarith only [hd]⟩

private theorem tilt_clip_bounds (R z : ℝ) (hR : 0 ≤ R) :
    |max (-R) (min z R)| ≤ |z| ∧ (|z| ≤ R → max (-R) (min z R) = z) := by
  have h₁ : -|z| ≤ max (-R) (min z R) :=
    (le_min (neg_abs_le z) ((neg_nonpos.mpr (abs_nonneg z)).trans hR)).trans (le_max_right _ _)
  have h₂ : max (-R) (min z R) ≤ |z| :=
    max_le ((neg_nonpos.mpr hR).trans (abs_nonneg z)) ((min_le_left _ _).trans (le_abs_self z))
  exact ⟨abs_le.mpr ⟨h₁, h₂⟩, fun h => by
    rw [min_eq_left ((le_abs_self z).trans h), max_eq_right ((neg_le_neg h).trans (neg_abs_le z))]⟩

private theorem tilt_sup_bounds {U L : ℝ} (f : ℝ → ℝ)
    (hl : -L ≤ f 0) (hu : ∀ z, f z ≤ U) :
    ∃ r : ℝ, (⨆ z, (f z : EReal)) = (r : EReal) ∧ -L ≤ r ∧ r ≤ U := by
  have hlo : ((-L : ℝ) : EReal) ≤ ⨆ z, (f z : EReal) :=
    (EReal.coe_le_coe_iff.mpr hl).trans (le_iSup (fun z : ℝ => (f z : EReal)) 0)
  have hup : (⨆ z, (f z : EReal)) ≤ (U : EReal) :=
    iSup_le fun z => EReal.coe_le_coe_iff.mpr (hu z)
  have hr := EReal.coe_toReal (hup.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hlo).ne'
  exact ⟨_, hr.symm, EReal.coe_le_coe_iff.mp (by rwa [← hr] at hlo),
    EReal.coe_le_coe_iff.mp (by rwa [← hr] at hup)⟩

private theorem tilt_sup_eventually_eq {b U L : ℝ} (hb : 0 < b)
    (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hF : ∀ n z, F n z ≤ U - b * |z| ^ 2)
    (hG : ∀ z, G z ≤ U - b * |z| ^ 2)
    (hF0 : ∀ n, -L ≤ F n 0) (hG0 : -L ≤ G 0)
    (heq : ∀ (n : ℕ) z, |z| ≤ (n : ℝ) → F n z = G z) :
    ∀ᶠ n in atTop, (⨆ z, (F n z : EReal)) = ⨆ z, (G z : EReal) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((U + L) / b))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfar (z : ℝ) (hz : ¬ |z| ≤ (n : ℝ)) : U - b * |z| ^ 2 ≤ -L := by
    have hh := hN.trans_le (hNn.trans (le_of_not_ge hz))
    have hsq : |z| ≤ |z| ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (abs_nonneg z) ((le_max_left _ _).trans hh.le)
    have h := (div_le_iff₀ hb).mp ((le_max_right _ _).trans (hh.le.trans hsq))
    linarith only [h, mul_comm b (|z| ^ 2)]
  apply le_antisymm <;> apply iSup_le <;> intro z
  · by_cases hz : |z| ≤ (n : ℝ)
    · rw [heq n z hz]
      exact le_iSup (fun x : ℝ => (G x : EReal)) z
    · exact le_iSup_of_le 0 (EReal.coe_le_coe_iff.mpr ((hF n z).trans ((hfar z hz).trans hG0)))
  · by_cases hz : |z| ≤ (n : ℝ)
    · rw [← heq n z hz]
      exact le_iSup (fun x : ℝ => (F n x : EReal)) z
    · exact le_iSup_of_le 0 (EReal.coe_le_coe_iff.mpr ((hG z).trans ((hfar z hz).trans (hF0 n))))

theorem tendsto_clippedTiltChange_mean (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (lam : ℝ) :
    (∀ R, Integrable (fun w => (clippedTiltChange t ht R lam w).toReal)
      (singleProductLaw μ W)) ∧
    Tendsto (fun R => eLpNorm (fun w => (clippedTiltChange t ht R lam w).toReal -
      (heightChange t ht univ (-2 * lam) 0 w).toReal) 1 (singleProductLaw μ W)) atTop (𝓝 0) := by
  obtain ⟨L, hiL, hlo⟩ := tilt_negative_diagonal_bound μ hμ t ht
  obtain ⟨b, hb, M, hM, h⟩ := exists_single_positive_intercept μ hμ t ht 1 one_pos
  obtain ⟨V, hV, hfield, hVint⟩ := h 0
  let d := 2 * |lam|
  let P (B : C(ℝ, ℝ)) := ⨆ z : ℝ, ENNReal.ofReal
    (Real.exp (B 0 - B z - (b / 2) * |z| ^ 2 + d * |z|))
  have hP : Measurable P := by
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro z
    apply Continuous.lowerSemicontinuous
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  obtain ⟨c, C, _, _, htail⟩ := single_brownian_parabola_moment W hW 1 (b / 2) one_pos (half_pos hb) d
  have hPint : (∫⁻ B, P B ∂(W : Measure C(ℝ, ℝ))) < ⊤ := by
    apply lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C * Real.exp (-c * 0 ^ 2)))
    refine (lintegral_mono fun B => iSup_le fun z => ?_).trans (htail 0 0 le_rfl)
    exact le_iSup_of_le ⟨z, abs_nonneg (z - 0)⟩ (by simp only [sub_zero, one_mul, le_refl])
  have hiP : Integrable (fun B => (P B).toReal) (W : Measure C(ℝ, ℝ)) :=
    ⟨hP.ennreal_toReal.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).2
        ((lintegral_mono fun B => ENNReal.ofReal_toReal_le).trans_lt hPint)⟩
  have hiV : Integrable (fun K => Real.exp (V K)) (μ : Measure Field) :=
    ⟨hV.exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)).2
        (by simpa only [one_mul] using hVint.trans_lt hM)⟩
  let ν := singleProductLaw μ W
  let U (w : BrownianField) := Real.exp (V w.1) + (P w.2).toReal
  let Bnd (w : BrownianField) := L w.1 + U w
  have hiU : Integrable U ν :=
    (measurePreserving_fst.integrable_comp_of_integrable hiV).add
      (measurePreserving_snd.integrable_comp_of_integrable hiP)
  have hiBnd : Integrable Bnd ν :=
    (measurePreserving_fst.integrable_comp_of_integrable hiL).add hiU
  let F (R : ℕ) (w : BrownianField) := (clippedTiltChange t ht R lam w).toReal
  let G (w : BrownianField) := (heightChange t ht univ (-2 * lam) 0 w).toReal
  have hF (R : ℕ) : Measurable (F R) := (measurable_clippedTiltChange t ht R lam).ereal_toReal
  have hG : Measurable G := (measurable_heightChange t ht univ (-2 * lam) 0).ereal_toReal
  have hgood : ∀ᵐ w ∂ν, (∀ R, ‖F R w‖ ≤ Bnd w) ∧ ‖G w‖ ≤ Bnd w ∧
      ∀ᶠ R in atTop, F R w = G w := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfield,
      Measure.quasiMeasurePreserving_snd.ae (hW.1.and (ae_lt_top hP hPint.ne))] with w hw hp
    let f (z : ℝ) := fieldAt w.1 0 t ht 0 z - w.2 z
    let fc (n : ℕ) (z : ℝ) := f z + 2 * lam * max (-(n : ℝ)) (min z n)
    let fl (z : ℝ) := f z + 2 * lam * z
    have hbase (z : ℝ) : f z + d * |z| ≤ U w - (b / 2) * |z| ^ 2 := by
      have h := ENNReal.toReal_mono hp.2.ne (le_iSup
        (fun z : ℝ => ENNReal.ofReal (Real.exp (w.2 0 - w.2 z -
          (b / 2) * |z| ^ 2 + d * |z|))) z)
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), hp.1, zero_sub] at h
      have he := (Real.add_one_le_exp (-w.2 z - (b / 2) * |z| ^ 2 + d * |z|)).trans h
      have hv := hw z
      rw [sub_zero] at hv
      dsimp only [f, U]
      linarith only [hv, he, Real.add_one_le_exp (V w.1)]
    have hmul {x z : ℝ} (hx : |x| ≤ |z|) : 2 * lam * x ≤ d * |z| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have hfc (n : ℕ) (z : ℝ) : fc n z ≤ U w - (b / 2) * |z| ^ 2 :=
      (add_le_add_right (hmul (tilt_clip_bounds n z (Nat.cast_nonneg n)).1) _).trans (hbase z)
    have hfl (z : ℝ) : fl z ≤ U w - (b / 2) * |z| ^ 2 :=
      (add_le_add_right (hmul le_rfl) _).trans (hbase z)
    have hc0 (n : ℕ) : -L w.1 ≤ fc n 0 := by
      simpa only [fc, f, hp.1, sub_zero, (tilt_clip_bounds n 0 (Nat.cast_nonneg n)).2
        (by simpa only [abs_zero] using (Nat.cast_nonneg n : (0 : ℝ) ≤ n)), mul_zero, add_zero]
        using (hlo w.1).2
    have hl0 : -L w.1 ≤ fl 0 := by
      simpa only [fl, f, hp.1, sub_zero, mul_zero, add_zero] using (hlo w.1).2
    have hU (z : ℝ) : U w - (b / 2) * |z| ^ 2 ≤ U w :=
      sub_le_self _ (mul_nonneg (half_pos hb).le (sq_nonneg _))
    have hnorm (g : ℝ → ℝ) (hg0 : -L w.1 ≤ g 0) (hgu : ∀ z, g z ≤ U w) :
        ‖(⨆ z, (g z : EReal)).toReal‖ ≤ Bnd w := by
      obtain ⟨r, hr, hrl, hru⟩ := tilt_sup_bounds g hg0 hgu
      rw [hr, EReal.toReal_coe, Real.norm_eq_abs]
      have hU0 : 0 ≤ U w := add_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
      exact abs_le.mpr ⟨by dsimp only [Bnd]; linarith only [hrl, hU0],
        by dsimp only [Bnd]; linarith only [hru, (hlo w.1).1]⟩
    have hfull : heightChange t ht univ (-2 * lam) 0 w = ⨆ z, (fl z : EReal) := by
      unfold heightChange
      apply le_antisymm
      · exact iSup_le fun z => le_iSup_of_le (z : ℝ) (by simp [fl, f, hp.1, neg_mul])
      · exact iSup_le fun z => le_iSup_of_le ⟨z, mem_univ z⟩ (by simp [fl, f, hp.1, neg_mul])
    refine ⟨fun n => hnorm (fc n) (hc0 n) (fun z => (hfc n z).trans (hU z)),
      ?_, ?_⟩
    · simpa only [G, hfull] using hnorm fl hl0 (fun z => (hfl z).trans (hU z))
    · exact (tilt_sup_eventually_eq (half_pos hb) fc fl hfc hfl hc0 hl0
        (fun n z hz => by simp only [fc, fl, (tilt_clip_bounds n z (Nat.cast_nonneg n)).2 hz])).mono
        (fun n hn => by simp only [F, G, hfull]; exact congrArg EReal.toReal hn)
  refine ⟨fun n => hiBnd.mono' (hF n).aestronglyMeasurable (hgood.mono fun _ hw => hw.1 n), ?_⟩
  have hd (n : ℕ) : AEStronglyMeasurable (fun w => ‖F n w - G w‖) ν :=
    ((hF n).sub hG).norm.aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ w ∂ν, ‖‖F n w - G w‖‖ ≤ 2 * Bnd w := by
    filter_upwards [hgood] with w hw
    rw [norm_norm]
    have h := norm_sub_le (F n w) (G w)
    linarith only [h, hw.1 n, hw.2.1]
  have hpoint : ∀ᵐ w ∂ν, Tendsto (fun n => ‖F n w - G w‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hgood] with w hw
    refine tendsto_const_nhds.congr' (hw.2.2.mono fun n hn => ?_)
    change 0 = ‖F n w - G w‖
    rw [hn, sub_self, norm_zero]
  have hlim := tendsto_integral_of_dominated_convergence (fun w => 2 * Bnd w)
    hd (hiBnd.const_mul 2) hdom hpoint
  have hlin (n : ℕ) : eLpNorm (fun w => F n w - G w) 1 ν =
      ENNReal.ofReal (∫ w, ‖F n w - G w‖ ∂ν) := by
    have hi : Integrable (fun w => ‖F n w - G w‖) ν :=
      (hiBnd.const_mul 2).mono' (hd n) (hdom n)
    rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal
      hi (Eventually.of_forall fun _ => norm_nonneg _)]
    · simp only [ofReal_norm]
    · exact ((hF n).sub hG).aestronglyMeasurable
  change Tendsto (fun n => eLpNorm (fun w => F n w - G w) 1 ν) atTop (𝓝 0)
  simpa only [hlin, ENNReal.ofReal_zero, integral_zero] using ENNReal.tendsto_ofReal hlim

end FPPFluctuations.Landscape.Single

end
