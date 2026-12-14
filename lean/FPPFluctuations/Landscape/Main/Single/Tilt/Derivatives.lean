module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Tilt.Defs
public import FPPFluctuations.Landscape.Main.Single.Reference.Parameters
public import Mathlib.Analysis.Calculus.Deriv.Basic
import FPPFluctuations.Landscape.Main.Single.Tilt.DriftLimit
import FPPFluctuations.Landscape.Main.Single.Positive.Moment
import FPPFluctuations.Landscape.Main.Single.Negative.NegativeMoment
import KPZDirectedLandscape.Brownian.Weight.Endpoint
import FPPFluctuations.Landscape.Main.Single.TiltLimit.TiltedLaw
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.ComplexMGF

/-! The two partial derivatives at opposite tilts are the clipped-drift means (ls:369–374). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private noncomputable def oppositePath (R : ℕ) (lam : ℝ) :=
  Brownian.addClippedDrifts (R : ℝ≥0) (2 * lam) (2 * -lam)

private theorem oppositePath_apply (R : ℕ) (lam : ℝ) (B : C(ℝ, ℝ)) (z : ℝ) :
    oppositePath R lam B z = B z - 2 * lam * max (-(R : ℝ)) (min z R) := by
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  change B z + (2 * lam * min (R : ℝ) (max 0 (-z)) +
    2 * -lam * min (R : ℝ) (max 0 z)) = _
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left (neg_nonpos.mpr hz), min_eq_right hR, max_eq_right hz,
      max_eq_right ((neg_nonpos.mpr hR).trans (le_min hz hR)), min_comm z]
    ring
  · rw [max_eq_right (neg_nonneg.mpr hz), max_eq_left hz, min_eq_right hR,
      min_eq_left (hz.trans hR)]
    rcases le_total (-z) (R : ℝ) with h | h
    · rw [min_eq_right h, max_eq_right (neg_le.mp h)]
      ring
    · rw [min_eq_left h, max_eq_left (le_neg.mp h)]
      ring

private theorem oppositePath_height (t : ℝ) (ht : 0 < t) (R : ℕ) (lam : ℝ)
    (w : BrownianField) (h0 : w.2 0 = 0) :
    heightChange t ht univ 0 0 (w.1, oppositePath R lam w.2) = clippedTiltChange t ht R lam w := by
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hh (z : ℝ) : fieldAt w.1 0 t ht 0 z - oppositePath R lam w.2 z +
      oppositePath R lam w.2 0 - 0 * (z - 0) =
      fieldAt w.1 0 t ht 0 z - w.2 z + 2 * lam * max (-(R : ℝ)) (min z R) := by
    simp only [oppositePath_apply, h0, min_eq_left hR, max_eq_right (neg_nonpos.mpr hR),
      mul_zero, sub_zero, sub_sub_eq_add_sub, add_comm]
    ring
  simp only [heightChange, hh, clippedTiltChange, iSup_subtype, iSup_univ]

private theorem oppositeTilt_abs_le (t : ℝ) (ht : 0 < t) (R : ℕ) (lam : ℝ)
    (w : BrownianField) (h0 : w.2 0 = 0) (r : ℝ)
    (hr : heightChange t ht univ 0 0 w = (r : EReal)) :
    |(clippedTiltChange t ht R lam w).toReal| ≤ |r| + 2 * |lam| * R := by
  let k := 2 * |lam| * (R : ℝ)
  let f (z : ℝ) := fieldAt w.1 0 t ht 0 z - w.2 z
  let g (z : ℝ) := f z + 2 * lam * max (-(R : ℝ)) (min z R)
  have he : (⨆ z, (f z : EReal)) = (r : EReal) := by
    rw [← hr]
    simp only [heightChange, h0, zero_mul, sub_zero, add_zero, f, iSup_subtype, iSup_univ]
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hab (z : ℝ) : |2 * lam * max (-(R : ℝ)) (min z R)| ≤ k := by
    rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_max_left _ _,
      max_le ((neg_nonpos.mpr hR).trans hR) (min_le_right _ _)⟩) (by positivity)
  have hu : clippedTiltChange t ht R lam w ≤ ((r + k : ℝ) : EReal) := by
    apply iSup_le
    intro z
    apply EReal.coe_le_coe_iff.mpr
    have hz : f z ≤ r := EReal.coe_le_coe_iff.mp
      ((le_iSup (fun x : ℝ => (f x : EReal)) z).trans_eq he)
    exact add_le_add hz ((le_abs_self _).trans (hab z))
  have hl : ((r - k : ℝ) : EReal) ≤ clippedTiltChange t ht R lam w := by
    apply (EReal.addLECancellable_coe k).add_le_add_iff_right.mp
    rw [← EReal.coe_add, sub_add_cancel, ← he]
    apply iSup_le
    intro z
    refine le_trans (b := (g z : EReal) + (k : EReal)) ?_ ?_
    · rw [← EReal.coe_add]
      apply EReal.coe_le_coe_iff.mpr
      have hh := (neg_abs_le (2 * lam * max (-(R : ℝ)) (min z R)))
      dsimp only [g, k] at *
      linarith only [hh, hab z]
    · exact add_le_add_left (le_iSup (fun x : ℝ => (g x : EReal)) z) _
  have hul := EReal.toReal_le_toReal hu
    ((EReal.bot_lt_coe _).trans_le hl).ne' (EReal.coe_ne_top _)
  have hll := EReal.toReal_le_toReal hl (EReal.coe_ne_bot _)
    (hu.trans_lt (EReal.coe_lt_top _)).ne
  rw [EReal.toReal_coe] at hul hll
  apply abs_le.mpr
  constructor
  · linarith only [hll, neg_abs_le r]
  · linarith only [hul, le_abs_self r]

private theorem integral_oppositePath (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (R : ℕ) (lam : ℝ)
    (g : BrownianField → ℂ) (hg : Measurable g) :
    (∫ w, g (w.1, oppositePath R lam w.2) ∂singleProductLaw μ W) =
      ∫ w, Complex.exp (singleTiltExponent R lam (-lam) w.2 : ℝ) * g w
        ∂singleProductLaw μ W := by
  let H := oppositePath R lam
  have hH : Measurable H := Brownian.measurable_addClippedDrifts _ _ _
  let ρ (B : C(ℝ, ℝ)) := ENNReal.ofReal (Real.exp (singleTiltExponent R lam (-lam) B))
  have hρ : Measurable ρ :=
    (measurable_singleTiltExponent _ _ _).exp.ennreal_ofReal
  have hmap : (W : Measure C(ℝ, ℝ)).map H = (W : Measure C(ℝ, ℝ)).withDensity ρ := by
    unfold H oppositePath
    rw [Brownian.map_addClippedDrifts_eq_withDensity ((isTwoSidedWienerVar2_iff_kp2 W).mp hW)]
    congr 1
    funext B
    congr 2
    simp only [singleTiltExponent, NNReal.coe_natCast]
    ring
  change (∫ w, g (Prod.map id H w) ∂(μ : Measure Field).prod (W : Measure C(ℝ, ℝ))) = _
  unfold singleProductLaw
  rw [← integral_map ((measurable_id.prodMap hH).aemeasurable) hg.aestronglyMeasurable,
    ← Measure.map_prod_map _ _ measurable_id hH, Measure.map_id, hmap,
    prod_withDensity_right hρ]
  have hd : Measurable (fun w : BrownianField => ρ w.2) := hρ.comp measurable_snd
  rw [integral_withDensity_eq_integral_toReal_smul hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ρ, ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, Complex.ofReal_exp]

private theorem tilt_endpoint_mean (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (x : ℝ) :
    (∫ w : BrownianField, w.2 x ∂singleProductLaw μ W) = 0 := by
  have hw := (isTwoSidedWienerVar2_iff_kp2 W).mp hW
  have hh : (fun B : C(ℝ, ℝ) => B x) =ᵐ[(W : Measure C(ℝ, ℝ))]
      (fun B => B x - B 0) :=
    hW.1.mono fun B hB => by simp only [hB, sub_zero]
  have h := (Brownian.hasLaw_increment hw 0 x).congr hh
  rw [singleProductLaw, integral_fun_snd (fun B : C(ℝ, ℝ) => B x)]
  have hm := h.integral_comp (f := id) continuous_id.aestronglyMeasurable
  simp only [Function.id_comp, id_eq, integral_id_gaussianReal, zero_mul] at hm
  rw [hm, smul_zero]

private theorem tilt_endpoint_exp (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (x a : ℝ) :
    Integrable (fun B : C(ℝ, ℝ) => Real.exp (a * |B x|)) (W : Measure C(ℝ, ℝ)) := by
  have hw := (isTwoSidedWienerVar2_iff_kp2 W).mp hW
  have hsigned (a : ℝ) : Integrable (fun B : C(ℝ, ℝ) => Real.exp (a * B x))
      (W : Measure C(ℝ, ℝ)) := by
    have hweight (s : ℝ) (T : ℝ≥0) (u : ℝ)
        (he : ∀ B : C(ℝ, ℝ), B 0 = 0 → u * (B (s + T) - B s) = a * B x) :
        Integrable (fun B : C(ℝ, ℝ) => Real.exp (a * B x)) (W : Measure C(ℝ, ℝ)) := by
      refine ((Brownian.integrable_endpointWeight hw s T u).norm.const_mul
        (Real.exp ((T : ℝ) * u ^ 2))).congr ?_
      filter_upwards [hW.1] with B h0
      have hh : Brownian.endpointWeight s T (u : ℂ) B =
          (Real.exp (u * (B (s + T) - B s) - (T : ℝ) * u ^ 2) : ℂ) := by
        simp only [Brownian.endpointWeight, Complex.ofReal_exp, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_pow]
      change Real.exp ((T : ℝ) * u ^ 2) * ‖Brownian.endpointWeight s T (u : ℂ) B‖ = _
      rw [hh, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, he B h0]
      congr 1
      ring
    rcases le_total 0 x with hx | hx
    · refine hweight 0 ⟨x, hx⟩ a (fun B h0 => ?_)
      change a * (B (0 + x) - B 0) = _
      rw [zero_add, h0, sub_zero]
    · refine hweight x ⟨-x, neg_nonneg.mpr hx⟩ (-a) (fun B h0 => ?_)
      change -a * (B (x + -x) - B x) = _
      rw [add_neg_cancel, h0, zero_sub, neg_mul_neg]
  exact integrable_exp_mul_abs (hsigned a) (hsigned (-a))

private theorem tilt_exp_sum_bound {q a b : ℝ} (hq : 0 ≤ q) :
    Real.exp (q * (a + b)) ≤ Real.exp ((2 * q) * a) + Real.exp ((2 * q) * b) := by
  rcases le_total a b with hab | hba
  · exact (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hab)] )).trans
      (le_add_of_nonneg_left (Real.exp_nonneg _))
  · exact (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hba)] )).trans
      (le_add_of_nonneg_right (Real.exp_nonneg _))

private theorem tilt_normalized_log_deriv {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℝ} (hX : Measurable X)
    {q : ℝ} (hq : 0 < q) (hi : Integrable (fun w => Real.exp (q * |X w|)) ν)
    (R : ℕ) :
    HasDerivAt (fun z : ℂ => Complex.log (∫ w, Complex.exp (z * X w - R * z ^ 2) ∂ν))
      ((∫ w, X w ∂ν) : ℂ) 0 := by
  have hz : (0 : ℝ) ∈ interior (integrableExpSet X ν) := by
    rw [mem_interior_iff_mem_nhds]
    refine mem_of_superset (Metric.ball_mem_nhds _ hq) fun a ha => ?_
    have ha' : |a| ≤ q := by
      exact (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha : |a| < q).le
    apply hi.mono' (hX.const_mul a).exp.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
  have hm := hasDerivAt_complexMGF (z := 0) (by simpa only [Complex.zero_re] using hz)
  have hm0 : complexMGF X ν 0 = 1 := by simp [complexMGF]
  have hq' : HasDerivAt (fun z : ℂ => Complex.exp (-(R : ℂ) * z ^ 2)) 0 0 := by
    have hp := ((hasDerivAt_id (0 : ℂ)).pow 2).const_mul (-(R : ℂ))
    simpa using hp.cexp
  have hp := hq'.mul hm
  have he (z : ℂ) : (∫ w, Complex.exp (z * X w - R * z ^ 2) ∂ν) =
      Complex.exp (-(R : ℂ) * z ^ 2) * complexMGF X ν z := by
    rw [complexMGF, ← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun w => ?_)
    rw [← Complex.exp_add]
    congr 1
    ring
  have hval : (∫ w, Complex.exp ((0 : ℂ) * X w - R * (0 : ℂ) ^ 2) ∂ν) = 1 := by
    rw [he, hm0]
    simp
  have hder : HasDerivAt (fun z : ℂ => ∫ w, Complex.exp (z * X w - R * z ^ 2) ∂ν)
      ((∫ w, X w ∂ν) : ℂ) 0 := by
    have hfun : (fun z : ℂ => ∫ w, Complex.exp (z * X w - R * z ^ 2) ∂ν) =
        (fun z : ℂ => Complex.exp (-(R : ℂ) * z ^ 2)) * complexMGF X ν := funext he
    rw [hfun]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Complex.exp_zero, one_mul, mul_one, zero_mul, zero_add, integral_complex_ofReal] using hp
  have hl : (∫ w, Complex.exp ((0 : ℂ) * X w - R * (0 : ℂ) ^ 2) ∂ν) ∈ Complex.slitPlane :=
    hval ▸ Complex.one_mem_slitPlane
  simpa only [Function.comp_def, hval, inv_one, one_mul] using
    (Complex.hasDerivAt_log hl).comp 0 hder

theorem single_oppositeTilt_derivatives (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) :
    ∃ ε > (0 : ℝ), ∀ (lam : ℝ), |lam| < ε → ∀ R : ℕ,
      let G := fun (l r : ℂ) =>
        Complex.log (∫ w, Complex.exp (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R)
          (heightChange t ht univ 0 0 w).toReal 0 (l, r, 0)) ∂singleProductLaw μ W)
      let current := ((∫ w, (clippedTiltChange t ht R lam w).toReal ∂singleProductLaw μ W) : ℂ)
      HasDerivAt (fun r => G lam r) current (-(lam : ℂ)) ∧
        HasDerivAt (fun l => G l (-lam)) current (lam : ℂ) := by
  obtain ⟨a, _, ha, _, hn⟩ := single_heightChange_negative_moment μ hμ W hW t ht
  obtain ⟨_, _, hp⟩ := single_heightChange_positive_moments μ hμ.2.2.2.1 W hW t ht a ha
  let ν := singleProductLaw μ W
  let : IsProbabilityMeasure ν := by unfold ν singleProductLaw; infer_instance
  let D (w : BrownianField) := (heightChange t ht univ 0 0 w).toReal
  have hD : Measurable D := (measurable_heightChange t ht univ 0 0).ereal_toReal
  have hiD : Integrable (fun w => Real.exp (a * |D w|)) ν :=
    integrable_exp_mul_abs (hp 0).1 (hn 0).1
  refine ⟨a / 2, half_pos ha, fun lam _hlam R => ?_⟩
  let C (w : BrownianField) := (clippedTiltChange t ht R lam w).toReal
  have hC : Measurable C := (measurable_clippedTiltChange t ht R lam).ereal_toReal
  have hiC : Integrable C ν := (tendsto_clippedTiltChange_mean μ hμ.2.2.2.1 W hW t ht lam).1 R
  let k : ℝ := 2 * |lam| * R
  have hpin : ∀ᵐ w ∂ν, w.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae hW.1
  have hcD : ∀ᵐ w ∂ν, |C w| ≤ |D w| + k := by
    filter_upwards [hpin, ae_heightChange_finite μ hμ.2.2.2.1 W hW t ht] with w h0 hfin
    obtain ⟨r, hr⟩ := hfin 0 0
    simpa only [C, D, hr, EReal.toReal_coe, k] using oppositeTilt_abs_le t ht R lam w h0 r hr
  have hmoment (x : ℝ) : Integrable (fun w => Real.exp ((a / 2) * |w.2 x + C w|)) ν := by
    have hb := (tilt_endpoint_exp W hW x a).comp_snd (μ : Measure Field)
    have hm : Measurable (fun w : BrownianField => w.2 x + C w) :=
      ((ContinuousMap.measurable_eval x).comp measurable_snd).add hC
    apply ((hb.add hiD).const_mul (Real.exp (a * k))).mono'
      (by simpa only [Real.norm_eq_abs] using (hm.norm.const_mul (a / 2)).exp.aestronglyMeasurable)
    filter_upwards [hcD] with w hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp ((a / 2) * (|w.2 x| + (|D w| + k))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right hw _)) (half_pos ha).le)
      _ ≤ Real.exp (a * k) * (Real.exp (a * |w.2 x|) + Real.exp (a * |D w|)) := by
        rw [show (a / 2) * (|w.2 x| + (|D w| + k)) =
          a / 2 * k + (a / 2) * (|w.2 x| + |D w|) by ring, Real.exp_add]
        gcongr
        · exact half_le_self ha.le
        · simpa only [show 2 * (a / 2) = a by ring] using
            (tilt_exp_sum_bound (a := |w.2 x|) (b := |D w|) (half_pos ha).le)
  have hnormalized (x : ℝ) :
      HasDerivAt (fun z : ℂ => Complex.log
        (∫ w, Complex.exp (z * (↑(w.2 x + C w) : ℂ) - R * z ^ 2) ∂ν))
        ((∫ w, C w ∂ν) : ℂ) 0 := by
    have hBX : Measurable (fun w : BrownianField => w.2 x) :=
      (ContinuousMap.measurable_eval x).comp measurable_snd
    have hb := (tilt_endpoint_exp W hW x 1).comp_snd (μ : Measure Field)
    have hbi : Integrable (fun w : BrownianField => w.2 x) ν := by
      apply hb.mono' hBX.aestronglyMeasurable
      filter_upwards with w
      rw [Real.norm_eq_abs, one_mul]
      linarith only [Real.add_one_le_exp |w.2 x|]
    have hX : Measurable (fun w : BrownianField => w.2 x + C w) := hBX.add hC
    have h := tilt_normalized_log_deriv hX (half_pos ha) (hmoment x) R
    have hs : (∫ w : BrownianField, w.2 x + C w ∂ν) = ∫ w, C w ∂ν := by
      rw [integral_add hbi hiC, tilt_endpoint_mean μ W hW x, zero_add]
    simpa only [integral_complex_ofReal, hs] using h
  have htranslate (x : ℝ) (c : ℂ) :
      HasDerivAt (fun z : ℂ => Complex.log
        (∫ w, Complex.exp ((z - c) * (↑(w.2 x + C w) : ℂ) - R * (z - c) ^ 2) ∂ν))
        ((∫ w, C w ∂ν) : ℂ) c := by
    refine HasDerivAt.comp_sub_const (f := fun z : ℂ => Complex.log
      (∫ w, Complex.exp (z * (↑(w.2 x + C w) : ℂ) - R * z ^ 2) ∂ν)) c c ?_
    rw [sub_self]
    exact hnormalized x
  have hchange (x : ℝ) (s : ℂ) (c : ℝ)
      (hx : ∀ B, oppositePath R lam B x = B x + 2 * c * R) :
      (∫ w, Complex.exp (singleTiltExponent R lam (-lam) w.2 : ℝ) *
        Complex.exp (s * (↑(w.2 x + D w) : ℂ) - R * s ^ 2 - s * (2 * (c : ℂ) * R)) ∂ν) =
      ∫ w, Complex.exp (s * (↑(w.2 x + C w) : ℂ) - R * s ^ 2) ∂ν := by
    let g (w : BrownianField) :=
      Complex.exp (s * (↑(w.2 x + D w) : ℂ) - R * s ^ 2 - s * (2 * (c : ℂ) * R))
    have hg : Measurable g := by
      unfold g
      have hxD : Measurable (fun w : BrownianField => w.2 x + D w) :=
        ((ContinuousMap.measurable_eval x).comp measurable_snd).add hD
      exact Complex.continuous_exp.measurable.comp
        (((Complex.measurable_ofReal.comp hxD).const_mul s).sub_const _ |>.sub_const _)
    rw [← integral_oppositePath μ W hW R lam g hg]
    apply integral_congr_ae
    filter_upwards [hpin] with w h0
    simp only [g, D, C, hx, oppositePath_height t ht R lam w h0]
    congr 1
    push_cast
    ring
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hright (B : C(ℝ, ℝ)) : oppositePath R lam B R = B R + 2 * (-lam) * R := by
    rw [oppositePath_apply, min_self, max_eq_right ((neg_nonpos.mpr hR).trans hR)]
    ring
  have hleft (B : C(ℝ, ℝ)) : oppositePath R lam B (-(R : ℝ)) = B (-(R : ℝ)) + 2 * lam * R := by
    rw [oppositePath_apply, min_eq_left ((neg_nonpos.mpr hR).trans hR), max_self]
    ring
  dsimp only
  constructor
  · have he (z : ℂ) :
        (∫ w, Complex.exp (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R)
          (D w) 0 (lam, z, 0)) ∂ν) =
        ∫ w, Complex.exp ((z - (-(lam : ℂ))) * (↑(w.2 R + C w) : ℂ) -
          R * (z - (-(lam : ℂ))) ^ 2) ∂ν := by
      rw [← hchange R _ (-lam) hright]
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      rw [← Complex.exp_add]
      congr 1
      simp only [singleEndpointExponent, singleTiltExponent, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_natCast,
        Complex.ofReal_zero, mul_zero, add_zero]
      ring
    change HasDerivAt (fun z : ℂ => Complex.log (∫ w, Complex.exp
      (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R) (D w) 0 (lam, z, 0)) ∂ν))
      ((∫ w, C w ∂ν) : ℂ) (-(lam : ℂ))
    simp only [he]
    exact htranslate R (-(lam : ℂ))
  · have he (z : ℂ) :
        (∫ w, Complex.exp (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R)
          (D w) 0 (z, -lam, 0)) ∂ν) =
        ∫ w, Complex.exp ((z - (lam : ℂ)) * (↑(w.2 (-(R : ℝ)) + C w) : ℂ) -
          R * (z - (lam : ℂ)) ^ 2) ∂ν := by
      rw [← hchange (-(R : ℝ)) _ lam hleft]
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      rw [← Complex.exp_add]
      congr 1
      simp only [singleEndpointExponent, singleTiltExponent, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_natCast,
        Complex.ofReal_zero, mul_zero, add_zero]
      ring
    change HasDerivAt (fun z : ℂ => Complex.log (∫ w, Complex.exp
      (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R) (D w) 0 (z, -lam, 0)) ∂ν))
      ((∫ w, C w ∂ν) : ℂ) (lam : ℂ)
    simp only [he]
    exact htranslate (-(R : ℝ)) (lam : ℂ)

end FPPFluctuations.Landscape.Single

end
