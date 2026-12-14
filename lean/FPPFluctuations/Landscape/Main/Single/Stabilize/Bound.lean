module

public import FPPFluctuations.Landscape.Main.Single.Stabilize.Compare
import FPPFluctuations.Landscape.Main.Single.Dual.Identity
import FPPFluctuations.Landscape.Main.Single.Backward.Center
import Mathlib.MeasureTheory.Function.L2Space

/-! Gaussian stabilization of the original generating integrals at ls:323. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem stabilize_exp_pair (a b : ℝ) :
    Real.exp (a + b) ≤ Real.exp (2 * a) + Real.exp (2 * b) := by
  rcases le_total a b with h | h
  · exact (Real.exp_le_exp.mpr (by linarith only [h])).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (by linarith only [h])).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

private theorem stabilize_exp_four (a b c d : ℝ) :
    Real.exp (a + b + c + d) ≤
      Real.exp (4 * a) + Real.exp (4 * b) + (Real.exp (4 * c) + Real.exp (4 * d)) := by
  have h := stabilize_exp_pair (a + b) (c + d)
  rw [← add_assoc, mul_add, mul_add] at h
  exact h.trans (add_le_add (by convert stabilize_exp_pair (2 * a) (2 * b) using 2 <;> ring)
    (by convert stabilize_exp_pair (2 * c) (2 * d) using 2 <;> ring))

private theorem stabilize_re_mul (z : ℂ) (x : ℝ) : (z * x).re ≤ ‖z‖ * |x| := by
  have he : (z * x).re = z.re * x := by simp [Complex.mul_re]
  rw [he]
  calc
    _ ≤ |z.re * x| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)

private theorem stabilize_exponent_bound {S ε k D M l r d m : ℝ} (p : SingleParameters)
    (hS : 0 ≤ S) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hp : ‖p‖ ≤ ε)
    (hd : |d| ≤ D + k) (hm : |m| ≤ M + 2 * k) :
    2 * (singleEndpointExponent S l r d m p).re ≤
      (4 * S + 8 * ε * k) + (2 * ε * |l| + 2 * ε * |r| + 4 * ε * D + 2 * ε * M) := by
  have h₁ : ‖p.1‖ ≤ ε := (le_max_left _ _).trans hp
  have hq : ‖p.2‖ ≤ ε := (le_max_right _ _).trans hp
  have h₂ : ‖p.2.1‖ ≤ ε := (le_max_left _ _).trans hq
  have h₃ : ‖p.2.2‖ ≤ ε := (le_max_right _ _).trans hq
  have hadd : ‖p.1 + p.2.1‖ ≤ 2 * ε := by linarith only [norm_add_le p.1 p.2.1, h₁, h₂]
  have hpow (z : ℂ) (hz : ‖z‖ ≤ ε) : ‖z ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz.trans he1)
  have hn : ‖p.1 ^ 2 + p.2.1 ^ 2‖ ≤ 2 := by
    linarith only [norm_add_le (p.1 ^ 2) (p.2.1 ^ 2), hpow p.1 h₁, hpow p.2.1 h₂]
  have hnorm : -(↑S * (p.1 ^ 2 + p.2.1 ^ 2) : ℂ).re ≤ 2 * S := by
    calc
      _ ≤ ‖(↑S : ℂ) * (p.1 ^ 2 + p.2.1 ^ 2)‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hn hS
  have hl := (stabilize_re_mul p.1 l).trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
  have hr := (stabilize_re_mul p.2.1 r).trans (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  have hcent (z : ℂ) (x v A : ℝ) (hz : ‖z‖ ≤ A) (hv : |x| ≤ v) (hA : 0 ≤ A) :
      (z * x).re ≤ A * v :=
    (stabilize_re_mul z x).trans
      ((mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hv hA))
  have hD := hcent (p.1 + p.2.1) d _ _ hadd hd (by positivity)
  have hM := hcent p.2.2 m _ _ h₃ hm he
  simp only [singleEndpointExponent, Complex.add_re, Complex.sub_re]
  linarith only [hl, hr, hnorm, hD, hM]

private theorem stabilize_square_bound {ν : Measure BrownianField} [IsProbabilityMeasure ν]
    {l r d m D M : BrownianField → ℝ} {S ε k a A N : ℝ}
    (p : SingleParameters) (hS : 0 ≤ S) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hea : 16 * ε ≤ a) (hp : ‖p‖ ≤ ε)
    (hF : Measurable (fun w => Complex.exp (singleEndpointExponent S (l w) (r w) (d w) (m w) p)))
    (hD : ∀ w, |d w| ≤ D w + k) (hM : ∀ w, |m w| ≤ M w + 2 * k)
    (hD₀ : ∀ w, 0 ≤ D w) (hM₀ : ∀ w, 0 ≤ M w)
    (hl : Integrable (fun w => Real.exp (8 * |l w|)) ν)
    (hr : Integrable (fun w => Real.exp (8 * |r w|)) ν)
    (hiD : Integrable (fun w => Real.exp (a * D w)) ν)
    (hiM : Integrable (fun w => Real.exp (8 * M w)) ν)
    (hlb : (∫ w, Real.exp (8 * |l w|) ∂ν) ≤ 2 * Real.exp (64 * S))
    (hrb : (∫ w, Real.exp (8 * |r w|) ∂ν) ≤ 2 * Real.exp (64 * S))
    (hDb : (∫ w, Real.exp (a * D w) ∂ν) ≤ A)
    (hMb : (∫ w, Real.exp (8 * M w) ∂ν) ≤ N) (hA : 0 ≤ A) (hN : 0 ≤ N) :
    let F (w : BrownianField) := Complex.exp (singleEndpointExponent S (l w) (r w) (d w) (m w) p)
    Integrable F ν ∧ Integrable (fun w => ‖F w‖ ^ 2) ν ∧
      (∫ w, ‖F w‖ ^ 2 ∂ν) ≤ (4 + (A + N)) * Real.exp (68 * S + 8 * ε * k) := by
  dsimp only
  let F (w : BrownianField) := Complex.exp (singleEndpointExponent S (l w) (r w) (d w) (m w) p)
  let G (w : BrownianField) := ‖F w‖ ^ 2
  let L (w : BrownianField) := Real.exp (8 * |l w|)
  let P (w : BrownianField) := Real.exp (8 * |r w|)
  let U (w : BrownianField) := Real.exp (a * D w)
  let V (w : BrownianField) := Real.exp (8 * M w)
  let K := Real.exp (4 * S + 8 * ε * k)
  let H (w : BrownianField) := K * (L w + P w + (U w + V w))
  have hle (w : BrownianField) : G w ≤ H w := by
    simp only [G, F, Complex.norm_exp, pow_two, ← Real.exp_add, ← two_mul]
    refine (Real.exp_le_exp.mpr (stabilize_exponent_bound p hS he he1 hp (hD w) (hM w))).trans ?_
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (stabilize_exp_four _ _ _ _).trans (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_))
    · apply Real.exp_le_exp.mpr
      exact (by nlinarith only [mul_le_mul_of_nonneg_right he1 (abs_nonneg (l w))] :
        4 * (2 * ε * |l w|) ≤ 8 * |l w|)
    · apply Real.exp_le_exp.mpr
      exact (by nlinarith only [mul_le_mul_of_nonneg_right he1 (abs_nonneg (r w))] :
        4 * (2 * ε * |r w|) ≤ 8 * |r w|)
    · exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hea (hD₀ w)])
    · exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right he1 (hM₀ w)])
  have hH : Integrable H ν := ((hl.add hr).add (hiD.add hiM)).const_mul _
  have hGi : Integrable G ν := hH.mono' (hF.norm.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle w)
  refine ⟨((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr hGi).integrable
    (by norm_num), hGi, (integral_mono hGi hH hle).trans ?_⟩
  change (∫ w, K * ((L + P) w + (U + V) w) ∂ν) ≤ _
  rw [integral_const_mul, integral_add (hl.add hr) (hiD.add hiM)]
  change K * ((∫ w, L w + P w ∂ν) + (∫ w, U w + V w ∂ν)) ≤ _
  rw [integral_add hl hr, integral_add hiD hiM]
  calc
    _ ≤ K * (2 * Real.exp (64 * S) + 2 * Real.exp (64 * S) + (A + N)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hlb hrb) (add_le_add hDb hMb)) (by positivity)
    _ ≤ K * ((4 + (A + N)) * Real.exp (64 * S)) := by
      have h64 : 1 ≤ Real.exp (64 * S) := Real.one_le_exp (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left h64 (add_nonneg hA hN)]
    _ = _ := by rw [mul_left_comm]; dsimp only [K]; rw [← Real.exp_add]; ring_nf

private theorem stabilize_error {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {E : Set Ω} (hE : MeasurableSet E) {F G : Ω → ℂ}
    (hF : Integrable F ν) (hG : Integrable G ν)
    (hFs : Integrable (fun w => ‖F w‖ ^ 2) ν) (hGs : Integrable (fun w => ‖G w‖ ^ 2) ν)
    (hEq : ∀ᵐ w ∂ν, w ∉ E → F w = G w) {A C c R : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hFb : (∫ w, ‖F w‖ ^ 2 ∂ν) ≤ A * Real.exp (c / 2 * R ^ 2))
    (hGb : (∫ w, ‖G w‖ ^ 2 ∂ν) ≤ A * Real.exp (c / 2 * R ^ 2))
    (hP : ν.real E ≤ C * Real.exp (-c * R ^ 2)) :
    ‖(∫ w, F w ∂ν) - ∫ w, G w ∂ν‖ ≤ 2 * √(A * C) * Real.exp (-(c / 4) * R ^ 2) := by
  let I := E.indicator (fun _ : Ω => (1 : ℝ))
  have hIm : Measurable I := measurable_const.indicator hE
  have hIs : (fun w => I w ^ (2 : ℕ)) = I := by
    funext w
    by_cases hw : w ∈ E <;> simp [I, hw]
  have hIi : Integrable I ν := (integrable_const (1 : ℝ)).indicator hE
  have hIp := (memLp_two_iff_integrable_sq hIm.aestronglyMeasurable).mpr (by rwa [hIs])
  have hI₀ : 0 ≤ᵐ[ν] I := Eventually.of_forall (indicator_nonneg fun _ _ => zero_le_one)
  have hmass : (∫ w, I w ^ (2 : ℝ) ∂ν) = ν.real E := by
    simp_rw [Real.rpow_two]
    rw [hIs, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  have hCS (J : Ω → ℂ) (hJ : Integrable J ν)
      (hJs : Integrable (fun w => ‖J w‖ ^ 2) ν)
      (hJb : (∫ w, ‖J w‖ ^ 2 ∂ν) ≤ A * Real.exp (c / 2 * R ^ 2)) :
      (∫ w, I w * ‖J w‖ ∂ν) ≤ √(A * C) * Real.exp (-(c / 4) * R ^ 2) := by
    have hJp := (memLp_two_iff_integrable_sq hJ.aestronglyMeasurable.norm).mpr hJs
    have hh : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hh hI₀
      (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa using hIp) (by simpa using hJp)
    rw [hmass, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
    simp_rw [Real.rpow_two] at hCS
    refine hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt hP) (Real.sqrt_le_sqrt hJb)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← Real.sqrt_mul (by positivity), mul_mul_mul_comm, mul_comm C A, ← Real.exp_add,
      Real.sqrt_mul (mul_nonneg hA hC), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    congr 2
    ring
  have hi (J : Ω → ℂ) (hJ : Integrable J ν) : Integrable (fun w => I w * ‖J w‖) ν := by
    convert hJ.norm.indicator hE using 1
    funext w
    by_cases hw : w ∈ E <;> simp [I, hw]
  rw [← integral_sub hF hG]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ w, I w * ‖F w‖ + I w * ‖G w‖ ∂ν := by
      apply integral_mono_ae (hF.sub hG).norm ((hi F hF).add (hi G hG))
      filter_upwards [hEq] with w hw
      change ‖F w - G w‖ ≤ I w * ‖F w‖ + I w * ‖G w‖
      by_cases hwE : w ∈ E
      · simpa only [I, indicator_of_mem hwE, one_mul] using norm_sub_le (F w) (G w)
      · simp only [I, indicator_of_notMem hwE, zero_mul, add_zero, hw hwE, sub_self, norm_zero, le_refl]
    _ ≤ _ := by
      rw [integral_add (hi F hF) (hi G hG), two_mul, add_mul]
      exact add_le_add (hCS F hF hFs hFb) (hCS G hG hGs hGb)

theorem exists_single_generating_radius_bound (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
      (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
      (∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
        IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
          (Y w x - (heightChange t ht univ 0 0 w).toReal)) ∧
      ∃ (ε c C : ℝ) (R₀ : ℕ), 0 < ε ∧ 0 < c ∧ 0 < C ∧ wedgeRadius f < (R₀ : ℝ) ∧
        ∀ R ≥ R₀, ∀ p ∈ Metric.ball 0 ε,
          Integrable (singleGeneratingIntegrand t ht f Y R p) (singleProductLaw μ W) ∧
          ‖(∫ w, singleGeneratingIntegrand t ht f Y (R + 1) p w ∂singleProductLaw μ W) -
            (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W)‖ ≤
            C * Real.exp (-c * (R : ℝ) ^ 2) := by
  obtain ⟨Y, hY, hYlaw, hYglb, _⟩ := ae_single_duality μ hμ.2.2.2.2.2 W hW t ht
  let ν := singleProductLaw μ W
  let : IsProbabilityMeasure ν := by unfold ν singleProductLaw; infer_instance
  let d (w : BrownianField) := (heightChange t ht univ 0 0 w).toReal
  have hd : Measurable d := (measurable_heightChange t ht univ 0 0).ereal_toReal
  have hback : ∀ᵐ w ∂ν, ∀ x : ℝ,
      Y w x = w.2 x - (heightChange t ht univ 0 x w).toReal + d w := by
    filter_upwards [hYglb] with w hw
    intro x
    have hval : is_backward_value w.1 w.2 t ht 0 x (Y w x - d w) := by
      simpa only [is_backward_value, zero_mul, add_zero] using hw x
    have hh := congrArg EReal.toReal (heightChange_eq_of_backward_value t ht 0 x _ w hval)
    simp only [EReal.toReal_coe, zero_mul, add_zero] at hh
    change Y w x = w.2 x - _ + d w
    linarith only [hh]
  obtain ⟨a, A, ha, hA, hmom⟩ := single_stabilize_abs_height_moment μ hμ W hW t ht
  obtain ⟨r, c, C, hr, hc, hC, htail⟩ := single_stabilize_bad_mass μ hμ W hW t ht f
  let ε := min 1 (min (a / 16) (c / 32))
  have he : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have he1 : ε ≤ 1 := min_le_left _ _
  have hea : 16 * ε ≤ a := by
    linarith only [(min_le_right (1 : ℝ) (min (a / 16) (c / 32))).trans (min_le_left _ _)]
  have hec : 8 * ε ≤ c / 4 := by
    linarith only [(min_le_right (1 : ℝ) (min (a / 16) (c / 32))).trans (min_le_right _ _)]
  let m (B : C(ℝ, ℝ)) := Real.exp (8 * |centeredWedgeMaximum f B|)
  have hmi : Integrable m (W : Measure C(ℝ, ℝ)) := single_stabilize_maximum_exp W hW f
  let N := |∫ B, m B ∂(W : Measure C(ℝ, ℝ))| + 1
  let Q := 4 + (A + N)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hsnd : HasLaw (Prod.snd : BrownianField → C(ℝ, ℝ)) (W : Measure C(ℝ, ℝ)) ν :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hBY : HasLaw Y (W : Measure C(ℝ, ℝ)) ν := ⟨hY.aemeasurable, hYlaw⟩
  have hM (Z : BrownianField → C(ℝ, ℝ)) (hZ : HasLaw Z (W : Measure C(ℝ, ℝ)) ν) :
      Integrable (fun w => m (Z w)) ν ∧ (∫ w, m (Z w) ∂ν) ≤ N := by
    refine ⟨hZ.integrable_fun_comp hmi, ?_⟩
    rw [show (∫ w, m (Z w) ∂ν) = _ from hZ.integral_comp hmi.aestronglyMeasurable]
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hendpoint (x : ℝ) : Integrable (fun w : BrownianField => Real.exp (8 * |w.2 x|)) ν ∧
      (∫ w : BrownianField, Real.exp (8 * |w.2 x|) ∂ν) ≤ 2 * Real.exp (64 * |x|) := by
    obtain ⟨hi, hb⟩ := single_stabilize_brownian_exp W hW x 8
    refine ⟨hsnd.integrable_fun_comp hi, ?_⟩
    rw [show (∫ w : BrownianField, Real.exp (8 * |w.2 x|) ∂ν) = _ from
      hsnd.integral_comp hi.aestronglyMeasurable]
    simpa only [show (8 : ℝ) ^ 2 = 64 by norm_num] using hb
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (max (wedgeRadius f) (max (2 * wedgeRadius f)
    (max r (max 1 (544 / c)))))
  refine ⟨Y, hY, hYlaw, hYglb, ε, c / 4, 4 * √(Q * C), R₀, he, by positivity,
    by positivity, (le_max_left _ _).trans_lt hR₀, ?_⟩
  intro R hR p hp
  let L := (R : ℝ)
  have hL₀ : (R₀ : ℝ) ≤ L := Nat.cast_le.mpr hR
  have hsize : max (wedgeRadius f) (max (2 * wedgeRadius f) (max r (max 1 (544 / c)))) ≤ L :=
    hR₀.le.trans hL₀
  have hsize' := max_le_iff.mp hsize
  have hsize'' := max_le_iff.mp hsize'.2
  have hsize''' := max_le_iff.mp hsize''.2
  have hrL := hsize'''.1
  have hL1 := (max_le_iff.mp hsize'''.2).1
  have hLc := (max_le_iff.mp hsize'''.2).2
  have hL : 0 ≤ L := (zero_le_one : (0 : ℝ) ≤ 1).trans hL1
  have hp' : ‖p‖ ≤ ε := (by simpa only [Metric.mem_ball, dist_zero_right] using hp : ‖p‖ < ε).le
  have hgrow {S : ℝ} (hS : S ≤ L + 1) : 68 * S + 8 * ε * L ^ 2 ≤ c / 2 * L ^ 2 := by
    have hh : 544 ≤ L * c := (div_le_iff₀ hc).mp hLc
    have hlin : 68 * S ≤ c / 4 * L ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hh hL, hS, hL1]
    linarith only [hlin, mul_le_mul_of_nonneg_right hec (sq_nonneg L)]
  have hestimate (S k : ℝ) (hS : 0 ≤ S) (hSL : S ≤ L + 1) (hk : k ≤ L ^ 2)
      (u v : BrownianField → ℝ) (Z : BrownianField → C(ℝ, ℝ))
      (hZ : HasLaw Z (W : Measure C(ℝ, ℝ)) ν)
      (hF : Measurable (fun w : BrownianField =>
        Complex.exp (singleEndpointExponent S (w.2 (-S)) (w.2 S) (u w) (v w) p)))
      (hu : ∀ w, |u w| ≤ |d w| + k)
      (hv : ∀ w, |v w| ≤ |centeredWedgeMaximum f (Z w)| + 2 * k) :
      let F (w : BrownianField) :=
        Complex.exp (singleEndpointExponent S (w.2 (-S)) (w.2 S) (u w) (v w) p)
      Integrable F ν ∧ Integrable (fun w => ‖F w‖ ^ 2) ν ∧
        (∫ w, ‖F w‖ ^ 2 ∂ν) ≤ Q * Real.exp (c / 2 * L ^ 2) := by
    obtain ⟨hi, hsq, hb⟩ := stabilize_square_bound p hS he.le he1 hea hp' hF hu hv
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (hendpoint (-S)).1 (hendpoint S).1
      (hmom 0).1 (hM Z hZ).1 (by simpa only [abs_neg, abs_of_nonneg hS] using (hendpoint (-S)).2)
      (by simpa only [abs_of_nonneg hS] using (hendpoint S).2) (hmom 0).2 (hM Z hZ).2 hA.le hN.le
    have hexp : 68 * S + 8 * ε * k ≤ c / 2 * L ^ 2 :=
      (add_le_add (show 68 * S ≤ 68 * S from le_rfl)
        (mul_le_mul_of_nonneg_left hk (show 0 ≤ 8 * ε by positivity))).trans
        (hgrow hSL)
    exact ⟨hi, hsq, hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hQ.le)⟩
  have hFP (S : ℕ) (hSL : (S : ℝ) ≤ L + 1) :
      Integrable (singleGeneratingIntegrand t ht f Y S p) ν ∧
      Integrable (fun w => ‖singleGeneratingIntegrand t ht f Y S p w‖ ^ 2) ν ∧
      (∫ w, ‖singleGeneratingIntegrand t ht f Y S p w‖ ^ 2 ∂ν) ≤
        Q * Real.exp (c / 2 * L ^ 2) := by
    have hme (x : ℝ) : Measurable (fun w : BrownianField => w.2 x) :=
      (ContinuousMap.measurable_eval x).comp measurable_snd
    have hm₀ := (measurable_single_stabilize_maximum f).comp hY
    have hmeas : Measurable (singleGeneratingIntegrand t ht f Y S p) := by
      change Measurable (fun w : BrownianField =>
        Complex.exp (singleEndpointExponent S (w.2 (-(S : ℝ))) (w.2 S) (d w)
          (centeredWedgeMaximum f (Y w)) p))
      unfold singleEndpointExponent
      exact Complex.continuous_exp.measurable.comp (by fun_prop)
    exact hestimate S 0 (Nat.cast_nonneg _) hSL (sq_nonneg _) d
      (centeredWedgeMaximum f ∘ Y) Y hBY hmeas (fun _ => by rw [add_zero])
      (fun _ => by rw [mul_zero, add_zero]; exact le_rfl)
  have hFC (S : ℝ) (hS : 0 ≤ S) (hSL : S ≤ L + 1) :
      Integrable (singleClippedIntegrand t ht f L S p) ν ∧
      Integrable (fun w => ‖singleClippedIntegrand t ht f L S p w‖ ^ 2) ν ∧
      (∫ w, ‖singleClippedIntegrand t ht f L S p w‖ ^ 2 ∂ν) ≤
        Q * Real.exp (c / 2 * L ^ 2) :=
    hestimate S (L ^ 2) hS hSL le_rfl _ _ Prod.snd hsnd
      (measurable_singleClippedIntegrand t ht f L S p)
      (fun w => (abs_singleClippedHeight_le t ht L 0 w).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (single_stabilize_clipped_max_le t ht f L)
  let E := singleStabilizeBad t ht f L
  have hEq (S : ℕ) : ∀ᵐ w ∂ν, w ∉ E →
      singleGeneratingIntegrand t ht f Y S p w = singleClippedIntegrand t ht f L S p w := by
    filter_upwards [hback] with w hw hgood
    have hread (x : ℝ) (hx : x ∈ insert 0 f.sites) :
        singleClippedHeight t ht L x w = (heightChange t ht univ 0 x w).toReal := by
      by_contra hn
      exact hgood (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hn⟩⟩)
    exact (single_clippedIntegrand_eq t ht f Y L S p w hw
      (hread 0 (Finset.mem_insert_self _ _))
      (fun x => hread x (Finset.mem_insert_of_mem x.property))).symm
  have hdiff (S : ℕ) (hSL : (S : ℝ) ≤ L + 1) :
      ‖(∫ w, singleGeneratingIntegrand t ht f Y S p w ∂ν) -
        ∫ w, singleClippedIntegrand t ht f L S p w ∂ν‖ ≤
        2 * √(Q * C) * Real.exp (-(c / 4) * L ^ 2) := by
    obtain ⟨hFi, hFs, hFb⟩ := hFP S hSL
    obtain ⟨hGi, hGs, hGb⟩ := hFC S (Nat.cast_nonneg _) hSL
    exact stabilize_error (measurableSet_singleStabilizeBad t ht f L) hFi hGi hFs hGs
      (hEq S) hQ.le hC.le hFb hGb (htail L hrL hsize''.1)
  have hR' : L ≤ L + 1 := le_add_of_nonneg_right zero_le_one
  have hsucc : ((R + 1 : ℕ) : ℝ) = L + 1 := by push_cast; rfl
  have hcomp := single_clipped_integral_eq μ W hW t ht f hL hsize'.1 hR' p
    (hFC L hL hR').1 (hFC (L + 1) (hL.trans hR') le_rfl).1
  refine ⟨(hFP R hR').1, ?_⟩
  have h1 := hdiff (R + 1) hsucc.le
  have h0 := hdiff R hR'
  rw [hsucc, ← hcomp] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (by rw [norm_sub_rev (∫ w, singleClippedIntegrand t ht f L L p w ∂ν)]; linarith only [h1, h0])

end FPPFluctuations.Landscape.Single

end
