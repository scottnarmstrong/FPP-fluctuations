module

public import FPPFluctuations.Landscape.Main.Transition.Window.WindowMaximum
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransform
import KPZDirectedLandscape.Brownian.Fdd.GridLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The finite wedge weight after sampling the Brownian path and integrating the
Lebesgue height at the anchor (landscape.tex lines 412–415). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The window weight before dividing by the sum of the two complex tilts. -/
@[expose] noncomputable def windowExp (r : ℝ) (l m : ℂ) (u v q : ℝ) : ℂ :=
  Complex.exp (l * u + m * v - r * (l ^ 2 + m ^ 2) + (l + m) * q)

/-- A bound for the window exponential with bounded coefficients. -/
theorem norm_windowExp_le {r l₀ m₀ p c u v q : ℝ} {l m : ℂ}
    (hr : 0 ≤ r) (hl : ‖l‖ ≤ l₀) (hm : ‖m‖ ≤ m₀)
    (hu : |u| ≤ p) (hv : |v| ≤ p) (hq : |q| ≤ c + p) :
    ‖windowExp r l m u v q‖ ≤
      Real.exp (r * (l₀ ^ 2 + m₀ ^ 2) + (l₀ + m₀) * c) *
        Real.exp (2 * (l₀ + m₀) * p) := by
  have hl₀ := (norm_nonneg l).trans hl
  have hm₀ := (norm_nonneg m).trans hm
  have hp := (abs_nonneg _).trans hu
  have hcp := (abs_nonneg _).trans hq
  have hab : ‖l + m‖ ≤ l₀ + m₀ := (norm_add_le _ _).trans (add_le_add hl hm)
  have he (z : ℂ) : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [windowExp, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Complex.add_re, Complex.sub_re, Complex.add_re]
  have h1 : (l * (u : ℂ)).re ≤ l₀ * p := by
    refine (he _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hl hu (abs_nonneg _) hl₀
  have h2 : (m * (v : ℂ)).re ≤ m₀ * p := by
    refine (he _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hm hv (abs_nonneg _) hm₀
  have h3 : -((r : ℂ) * (l ^ 2 + m ^ 2)).re ≤ r * (l₀ ^ 2 + m₀ ^ 2) := by
    rw [← Complex.neg_re]
    refine (he _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    apply mul_le_mul_of_nonneg_left _ hr
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hl 2)
      (pow_le_pow_left₀ (norm_nonneg _) hm 2)
  have h4 : ((l + m) * (q : ℂ)).re ≤ (l₀ + m₀) * (c + p) := by
    refine (he _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hab hq (abs_nonneg _) (add_nonneg hl₀ hm₀)
  linarith only [h1, h2, h3, h4]

private theorem window_rootGaussian_eq (J : Finset ℝ) :
    KPZDirectedLandscape.gridGaussian J = Brownian.gridGaussian 2 0 J := by
  classical
  unfold KPZDirectedLandscape.gridGaussian Brownian.gridGaussian
  congr 1
  funext x
  congr 1
  apply NNReal.eq
  unfold KPZDirectedLandscape.gridIncrementVariance Brownian.gridIncrementVariance
  have hp : Brownian.gridPredecessorDistance 0 J x =
      (insert (0 : ℝ) ((J.filter fun y => 0 < (x : ℝ) * y ∧
        |y| < |(x : ℝ)|).image abs)).max' (Finset.insert_nonempty _ _) := by
    unfold Brownian.gridPredecessorDistance
    simp only [sub_zero, gt_iff_lt, mul_comm (↑x : ℝ)]
  rw [← hp, Real.coe_toNNReal]
  · change _ = ((2 : ℝ≥0) : ℝ) * (_ - _)
    norm_num
  · have hv := (Brownian.gridIncrementVariance 2 0 J x).property
    change 0 ≤ ((2 : ℝ≥0) : ℝ) * (|(x : ℝ) - 0| -
      Brownian.gridPredecessorDistance 0 J x) at hv
    simpa using hv

private theorem window_rootBrownian_eq (J : Finset ℝ) (w : J → ℝ) (x : J) :
    KPZDirectedLandscape.gridBrownian J w x = Brownian.gridHeights 0 0 0 J w x := by
  classical
  unfold KPZDirectedLandscape.gridBrownian Brownian.gridHeights Brownian.gridBrownian
  simp only [sub_zero, zero_mul, zero_add, add_zero, gt_iff_lt, mul_comm (↑x : ℝ)]

private theorem window_sample_integral (J : Finset ℝ) (f : (J → ℝ) → ℂ) (hf : Measurable f) :
    (∫ w, f (KPZDirectedLandscape.gridBrownian J w) ∂KPZDirectedLandscape.gridGaussian J) =
      ∫ B : C(ℝ, ℝ), f (fun x : J => B x) ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  rw [window_rootGaussian_eq]
  rw [show KPZDirectedLandscape.gridBrownian J = Brownian.gridHeights 0 0 0 J from
    funext fun w => funext (window_rootBrownian_eq J w)]
  rw [← integral_map (Brownian.measurable_gridHeights 0 0 0 J).aemeasurable hf.aestronglyMeasurable]
  change ∫ x, f x ∂Brownian.gridLaw 2 0 0 J = _
  rw [← (Brownian.is_two_sided_brownian_iff_gridLaw 2 0 _).mp
    (Brownian.is_two_sided_brownian_brownianLaw 2 0) J]
  exact integral_map ((Measurable.of_eval fun x : J =>
    ContinuousMap.measurable_eval (x : ℝ)).aemeasurable) hf.aestronglyMeasurable

private theorem window_exp_integrableOn_Iic {a : ℂ} (ha : 0 < a.re) (c : ℝ) :
    IntegrableOn (fun z : ℝ => Complex.exp (a * z)) (Iic c) := by
  refine (integrableOn_exp_mul_Iic ha c).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun z => by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem window_integral_exp_Iic {a : ℂ} (ha : 0 < a.re) (c : ℝ) :
    (∫ z in Iic c, Complex.exp (a * (z : ℝ))) = a⁻¹ * Complex.exp (a * c) := by
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at ha
    exact (lt_irrefl _ ha)
  have hd (z : ℝ) :
      HasDerivAt (fun t : ℝ => a⁻¹ * Complex.exp (a * t)) (Complex.exp (a * z)) z := by
    have hc : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a z := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul a
    convert hc.cexp.const_mul a⁻¹ using 1
    rw [mul_left_comm, inv_mul_cancel₀ ha0, mul_one]
  have hf : Tendsto (fun z : ℝ => Complex.exp (a * (z : ℝ))) atBot (𝓝 0) := by
    apply Complex.tendsto_exp_nhds_zero_iff.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (tendsto_const_mul_atBot_of_pos ha).mpr tendsto_id
  have hf' : Tendsto (fun z : ℝ => a⁻¹ * Complex.exp (a * (z : ℝ))) atBot (𝓝 (0 : ℂ)) := by
    simpa only [mul_zero] using hf.const_mul a⁻¹
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => hd z)
    (window_exp_integrableOn_Iic ha c) hf', sub_zero]

private theorem wedgeRadius_nonneg_window (w : FiniteWedge) : 0 ≤ wedgeRadius w := by
  classical
  unfold wedgeRadius
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem wedge_sites_subset_window (w : FiniteWedge) :
    (w.sites : Set ℝ) ⊆ Icc (-wedgeRadius w) (wedgeRadius w) := by
  classical
  intro x hx
  apply abs_le.mp
  unfold wedgeRadius
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs hx))

private theorem measurable_window_get_grid (w : FiniteWedge) (z : ℝ) (lam mu : RightHalfPlane) :
    Measurable (fun B : wedgeGrid w → ℝ =>
      if ∃ i : w.sites, z + B ⟨i, by simp [wedgeGrid, i.property]⟩ ≤ w.height i then
        Complex.exp ((lam : ℂ) * (z + B ⟨-wedgeRadius w, by simp [wedgeGrid]⟩) +
          (mu : ℂ) * (z + B ⟨wedgeRadius w, by simp [wedgeGrid]⟩) -
          (wedgeRadius w : ℂ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2))
      else 0) := by
  classical
  apply Measurable.ite
  · simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun _ => measurableSet_le
      (measurable_const.add (measurable_pi_apply _)) measurable_const
  · fun_prop
  · exact measurable_const

/-- Integrating the anchor height in the root transform yields a path expectation at the
radius of the wedge. -/
theorem wedgeTransform_eq_windowGridWeight (w : FiniteWedge) (H : C(ℝ, ℝ))
    (hH : ∀ i : w.sites, w.height i = H i) (lam mu : RightHalfPlane) :
    wedgeTransform w lam mu =
      ((lam : ℂ) + (mu : ℂ))⁻¹ * ∫ B : C(ℝ, ℝ),
        windowExp (wedgeRadius w) lam mu (B (-wedgeRadius w)) (B (wedgeRadius w))
          (windowGridMaximum H w.sites w.nonempty B)
        ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  classical
  let r := wedgeRadius w
  let R : ℝ≥0 := ⟨r, wedgeRadius_nonneg_window w⟩
  let l := (lam : ℂ)
  let m := (mu : ℂ)
  let a := l + m
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  have ha : 0 < a.re := add_pos lam.property mu.property
  let q := windowGridMaximum H w.sites w.nonempty
  let k (B : C(ℝ, ℝ)) := l * B (-r) + m * B r - (r : ℂ) * (l ^ 2 + m ^ 2)
  let F (z : ℝ) (B : C(ℝ, ℝ)) := if z ≤ q B then Complex.exp (a * z + k B) else 0
  have hq B := isGreatest_windowGridMaximum H w.sites w.nonempty B
  have hhit (z : ℝ) (B : C(ℝ, ℝ)) :
      (∃ i : w.sites, z + B i ≤ w.height i) ↔ z ≤ q B := by
    constructor
    · rintro ⟨i, hi⟩
      exact (le_sub_iff_add_le.mpr (hH i ▸ hi)).trans
        ((hq B).2 ⟨i, i.property, rfl⟩)
    · intro hz
      obtain ⟨x, hx, he⟩ := (hq B).1
      refine ⟨⟨x, hx⟩, ?_⟩
      rw [hH]
      exact le_sub_iff_add_le.mp (hz.trans_eq he.symm)
  have hkre : Measurable k := by
    refine ((measurable_const.mul ?_).add (measurable_const.mul ?_)).sub measurable_const
    · exact Complex.continuous_ofReal.measurable.comp (ContinuousMap.measurable_eval _)
    · exact Complex.continuous_ofReal.measurable.comp (ContinuousMap.measurable_eval _)
  have hmeas : Measurable (Function.uncurry F) := by
    apply Measurable.ite (measurableSet_le measurable_fst
      ((measurable_windowGridMaximum H w.sites w.nonempty).comp measurable_snd))
    · exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).add
          (hkre.comp measurable_snd))
    · exact measurable_const
  have hn (B : C(ℝ, ℝ)) (z : ℝ) :
      ‖F z B‖ = (Iic (q B)).indicator (fun z => Real.exp (a.re * z) * Real.exp (k B).re) z := by
    by_cases hz : z ≤ q B
    · dsimp only [F]
      rw [ite_eq_left hz, indicator_of_mem (show z ∈ Iic (q B) from hz), Complex.norm_exp, Complex.add_re, Real.exp_add]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · dsimp only [F]
      rw [ite_eq_right hz, indicator_of_notMem (show z ∉ Iic (q B) from hz), norm_zero]
  have hnorm (B : C(ℝ, ℝ)) :
      (∫ z, ‖F z B‖) = (a.re)⁻¹ * ‖windowExp r l m (B (-r)) (B r) (q B)‖ := by
    simp_rw [hn]
    rw [integral_indicator measurableSet_Iic, integral_mul_const, integral_exp_mul_Iic ha,
      windowExp, Complex.norm_exp]
    have he : (k B + a * (q B : ℝ)).re = (k B).re + a.re * q B := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    change Real.exp (a.re * q B) / a.re * Real.exp (k B).re =
      (a.re)⁻¹ * Real.exp ((k B + a * (q B : ℂ)).re)
    rw [he, Real.exp_add]
    ring
  have hr0 : 0 ≤ r := R.coe_nonneg
  have hR : -r ≤ r := (neg_nonpos.mpr hr0).trans hr0
  have hcb : ∃ c : ℝ, ∀ x ∈ Icc (-r) r, |H x| ≤ c := by
    obtain ⟨c, hc⟩ := (isCompact_Icc.image H.continuous.abs).bddAbove
    exact ⟨c, fun x hx => hc ⟨x, hx, rfl⟩⟩
  obtain ⟨c, hc⟩ := hcb
  have hnorm_int : Integrable (fun B => ∫ z, ‖F z B‖) W := by
    simp_rw [hnorm]
    apply Integrable.const_mul
    refine ((integrable_exp_windowPathBound R (2 * (‖l‖ + ‖m‖))).const_mul
      (Real.exp (r * (‖l‖ ^ 2 + ‖m‖ ^ 2) + (‖l‖ + ‖m‖) * c))).mono' ?_ ?_
    · have he : Measurable (fun B : C(ℝ, ℝ) =>
          windowExp r l m (B (-r)) (B r) (q B)) := by
        exact Complex.continuous_exp.measurable.comp
          (hkre.add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_windowGridMaximum H w.sites w.nonempty))))
      exact he.norm.aestronglyMeasurable
    · filter_upwards with B
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine norm_windowExp_le R.coe_nonneg le_rfl le_rfl
        (abs_eval_le_windowPathBound R B ⟨le_rfl, hR⟩)
        (abs_eval_le_windowPathBound R B ⟨hR, le_rfl⟩) ?_
      obtain ⟨x, hx, he⟩ := (hq B).1
      change |windowGridMaximum H w.sites w.nonempty B| ≤ _
      rw [← he]
      have hxc := wedge_sites_subset_window w hx
      exact (abs_sub _ _).trans (add_le_add (hc x hxc) (abs_eval_le_windowPathBound R B hxc))
  have hint : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod W) := by
    refine (integrable_prod_iff' (μ := volume) (ν := W) hmeas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun B => ?_, hnorm_int⟩
    have hi : IntegrableOn (fun z : ℝ => Complex.exp (a * z) * Complex.exp (k B))
        (Iic (q B)) := (window_exp_integrableOn_Iic ha (q B)).mul_const _
    rw [← integrable_indicator_iff measurableSet_Iic] at hi
    change Integrable (fun z => F z B) volume
    convert hi using 1
    funext z
    by_cases hz : z ≤ q B
    · dsimp only [F]
      rw [ite_eq_left hz, indicator_of_mem (show z ∈ Iic (q B) from hz), Complex.exp_add]
    · dsimp only [F]
      rw [ite_eq_right hz, indicator_of_notMem (show z ∉ Iic (q B) from hz)]
  have hsample (z : ℝ) :
      (∫ u, wedgeTransformIntegrand w lam mu z u ∂gridGaussian (wedgeGrid w)) =
        ∫ B, F z B ∂W := by
    rw [show (∫ u, wedgeTransformIntegrand w lam mu z u ∂gridGaussian (wedgeGrid w)) =
      (∫ u, (fun v : wedgeGrid w → ℝ =>
        if ∃ i : w.sites, z + v ⟨i, by simp [wedgeGrid, i.property]⟩ ≤ w.height i then
          Complex.exp (l * (z + v ⟨-r, by simp [r, wedgeGrid]⟩) +
            m * (z + v ⟨r, by simp [r, wedgeGrid]⟩) - (r : ℂ) * (l ^ 2 + m ^ 2))
        else 0) (KPZDirectedLandscape.gridBrownian (wedgeGrid w) u)
        ∂gridGaussian (wedgeGrid w)) by
          apply integral_congr_ae
          filter_upwards with u
          unfold wedgeTransformIntegrand
          dsimp only [r, l, m]
          push_cast
          rfl, window_sample_integral _ _
          (measurable_window_get_grid w z lam mu)]
    apply integral_congr_ae
    filter_upwards with B
    dsimp only [F]
    by_cases hz : z ≤ q B
    · rw [ite_eq_left ((hhit z B).mpr hz), ite_eq_left hz]
      congr 1
      dsimp [a, k]
      ring
    · rw [ite_eq_right (fun hh => hz ((hhit z B).mp hh)), ite_eq_right hz]
  unfold wedgeTransform
  simp_rw [hsample]
  rw [integral_integral_swap hint, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with B
  have he : (fun z => F z B) = (Iic (q B)).indicator (fun z => Complex.exp (a * z) * Complex.exp (k B)) := by
    funext z
    by_cases hz : z ≤ q B
    · dsimp only [F]
      rw [ite_eq_left hz, indicator_of_mem (show z ∈ Iic (q B) from hz), Complex.exp_add]
    · dsimp only [F]
      rw [ite_eq_right hz, indicator_of_notMem (show z ∉ Iic (q B) from hz)]
  rw [he, integral_indicator measurableSet_Iic, integral_mul_const, window_integral_exp_Iic ha,
    mul_assoc, ← Complex.exp_add, windowExp, add_comm]

end FPPFluctuations.Landscape.Transition
