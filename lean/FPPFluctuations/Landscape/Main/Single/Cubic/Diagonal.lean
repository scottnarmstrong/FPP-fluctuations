module

public import FPPFluctuations.Landscape.Main.Single.Cubic.Cubic
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius
import FPPFluctuations.Landscape.Main.Single.Dual.Identity
import FPPFluctuations.Landscape.Main.Single.LogLimit.LogLimit
import FPPFluctuations.Landscape.Main.Single.Reference.Radius

/-! The cubic multiplier for the diagonal generating mean (ls:375–380). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private def cubicDiagonalParameters (p : ℂ × ℂ) : SingleParameters :=
  (p.1, p.2, p.1 + p.2)

private theorem cubic_diagonal_mapsTo {r s : ℝ} (hrs : 2 * r ≤ s) :
    MapsTo cubicDiagonalParameters (Metric.ball 0 r) (Metric.ball 0 s) := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hp
  rw [Metric.mem_ball, dist_zero_right, cubicDiagonalParameters,
    Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  have hr : 0 < r := (norm_nonneg _).trans_lt hp.1
  refine ⟨by linarith only [hp.1, hrs, hr], by linarith only [hp.2, hrs, hr], ?_⟩
  exact (norm_add_le _ _).trans_lt (by linarith only [hp.1, hp.2, hrs])

private theorem cubic_centered_path_eq (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (Y Z : BrownianField → C(ℝ, ℝ))
    (hY : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
        (Y w x - (heightChange t ht univ 0 0 w).toReal))
    (hZ : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
        (Z w x - (heightChange t ht univ 0 0 w).toReal)) :
    Y =ᵐ[singleProductLaw μ W] Z := by
  filter_upwards [hY, hZ] with w hwY hwZ
  ext x
  exact sub_left_inj.mp ((hwY x).unique (hwZ x))

private theorem cubic_exp_locallyUniformly {P : Type*} [TopologicalSpace P] {S : Set P}
    {F : ℕ → P → ℂ} {G : P → ℂ}
    (hlim : TendstoLocallyUniformlyOn (fun n p => Complex.log (F n p)) G atTop S)
    (hF : ∀ᶠ n in atTop, ∀ p ∈ S, ‖F n p - 1‖ < 1 / 2) :
    TendstoLocallyUniformlyOn F (fun p => Complex.exp (G p)) atTop S := by
  let D := Metric.closedBall (1 : ℂ) (1 / 2)
  have hD : D ⊆ Complex.slitPlane :=
    (Metric.closedBall_subset_ball (by norm_num)).trans Complex.ball_one_subset_slitPlane
  have hc : IsCompact (Complex.log '' D) := (isCompact_closedBall _ _).image_of_continuousOn
    (fun z hz => (continuousAt_clog (hD hz)).continuousWithinAt)
  have hFD : ∀ᶠ n in atTop, MapsTo (fun p => Complex.log (F n p)) S (Complex.log '' D) := by
    filter_upwards [hF] with n hn p hp
    exact ⟨F n p, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hn p hp).le), rfl⟩
  have hGD : MapsTo G S (Complex.log '' D) := fun p hp =>
    hc.isClosed.mem_of_tendsto (hlim.tendsto_at hp) (hFD.mono fun _ hn => hn hp)
  have huc := hc.uniformContinuousOn_of_continuous Complex.continuous_exp.continuousOn
  have hexp := huc.comp_tendstoLocallyUniformlyOn hlim hGD hFD
  apply hexp.congr_inseparable
  filter_upwards [hF] with n hn p hp
  have hFn : F n p ∈ D := Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hn p hp).le)
  exact inseparable_iff_eq.mpr (Complex.exp_log (Complex.slitPlane_ne_zero (hD hFn)))

private theorem cubic_reference_diagonal_ne_zero (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (R : ℕ) (hR : wedgeRadius f ≤ R) :
    ∃ r > (0 : ℝ), ∀ p ∈ Metric.ball (0 : ℂ × ℂ) r,
      (∫ B, singleReferenceIntegrand f R (cubicDiagonalParameters p) B
        ∂(W : Measure C(ℝ, ℝ))) ≠ 0 := by
  let ν := (W : Measure C(ℝ, ℝ))
  let X (B : C(ℝ, ℝ)) := B (-(R : ℝ)) + centeredWedgeMaximum f B
  let Y (B : C(ℝ, ℝ)) := B R + centeredWedgeMaximum f B
  let q (p : ℂ × ℂ) := (R : ℂ) * (p.1 ^ 2 + p.2 ^ 2)
  let A (p : ℂ × ℂ) (B : C(ℝ, ℝ)) := Complex.exp (p.1 * X B + p.2 * Y B)
  have he (p : ℂ × ℂ) (B : C(ℝ, ℝ)) :
      singleReferenceIntegrand f R (cubicDiagonalParameters p) B =
        Complex.exp (-q p) * A p B := by
    rw [← Complex.exp_add]
    unfold q X Y singleReferenceIntegrand singleEndpointExponent cubicDiagonalParameters
    congr 1
    push_cast
    ring
  have hAi (p : ℂ × ℂ) : Integrable (A p) ν := by
    have hi := (single_reference_independent_radius W hW f R R hR hR
      (cubicDiagonalParameters p)).1
    have h := hi.const_mul (Complex.exp (q p))
    apply h.congr (Eventually.of_forall fun B => ?_)
    change Complex.exp (q p) * singleReferenceIntegrand f R (cubicDiagonalParameters p) B = A p B
    rw [he, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  let sign (b : Bool) : ℂ := if b then 1 else -1
  let corner (s : Bool × Bool) : ℂ × ℂ := (sign s.1, sign s.2)
  have hsign (x : ℝ) :
      (sign (decide (0 ≤ x)) * (x : ℂ)).re = |x| := by
    by_cases hx : 0 ≤ x
    · simp [sign, hx, abs_of_nonneg hx]
    · simp [sign, hx, abs_of_neg (lt_of_not_ge hx)]
  let bound (B : C(ℝ, ℝ)) := ∑ s : Bool × Bool, ‖A (corner s) B‖
  have hbound : Integrable bound ν :=
    integrable_finsetSum Finset.univ fun s _ => (hAi (corner s)).norm
  have hdom (p : ℂ × ℂ) (hp : ‖p‖ < 1) (B : C(ℝ, ℝ)) : ‖A p B‖ ≤ bound B := by
    let s : Bool × Bool := (decide (0 ≤ X B), decide (0 ≤ Y B))
    have hpart (z : ℂ) (hz : ‖z‖ ≤ 1) (x : ℝ) : (z * (x : ℂ)).re ≤ |x| := by
      calc
        _ ≤ ‖z * (x : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |x| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz (abs_nonneg x)
    have h₁ : ‖p.1‖ ≤ 1 := (le_max_left _ ‖p.2‖).trans hp.le
    have h₂ : ‖p.2‖ ≤ 1 := (le_max_right ‖p.1‖ _).trans hp.le
    calc
      ‖A p B‖ ≤ ‖A (corner s) B‖ := by
        simp only [A, Complex.norm_exp, Complex.add_re, corner, s, hsign]
        exact Real.exp_le_exp.mpr (add_le_add (hpart p.1 h₁ _) (hpart p.2 h₂ _))
      _ ≤ bound B := Finset.single_le_sum (f := fun s => ‖A (corner s) B‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
  have hcont : ContinuousAt (fun p => ∫ B, A p B ∂ν) 0 := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact Eventually.of_forall fun p => (hAi p).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) (by norm_num : (0 : ℝ) < 1)]
        with p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact Eventually.of_forall (hdom p hp)
    · exact hbound
    · exact Eventually.of_forall fun B =>
        (show Continuous (fun p => A p B) by unfold A; fun_prop).continuousAt
  have hc : ContinuousAt (fun p => ∫ B, singleReferenceIntegrand f R
      (cubicDiagonalParameters p) B ∂ν) 0 := by
    simpa only [he, integral_const_mul] using
      (show Continuous (fun p => Complex.exp (-q p)) by unfold q; fun_prop).continuousAt.fun_mul hcont
  have hone : (∫ B, singleReferenceIntegrand f R (cubicDiagonalParameters 0) B ∂ν) = 1 := by
    simp [singleReferenceIntegrand, singleEndpointExponent, cubicDiagonalParameters, ν]
  have hev : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
      (∫ B, singleReferenceIntegrand f R (cubicDiagonalParameters p) B ∂ν) ≠ 0 := by
    apply hc.tendsto.eventually (p := fun z : ℂ => z ≠ 0)
    rw [hone]
    exact isOpen_compl_singleton.mem_nhds (by simp)
  exact Metric.mem_nhds_iff.mp hev

/-- The diagonal generating limit conditional on the endpoint split of ls:312–317. -/
theorem exists_single_cubic_diagonal_limit_of_inputs
    (h_exists_single_endpoint_split :
      ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
        (t : ℝ) (ht : 0 < t) (f : FiniteWedge),
        ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
          (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
          (∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
            IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
              (Y w x - (heightChange t ht univ 0 0 w).toReal)) ∧
          ∃ (ε : ℝ) (R₀ : ℕ) (L H : ℂ → ℂ), 0 < ε ∧ wedgeRadius f < (R₀ : ℝ) ∧
            L 0 = 0 ∧ H 0 = 0 ∧ AnalyticOnNhd ℂ L (Metric.ball 0 ε) ∧
            AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
            let F := singleGeneratingIntegrand t ht f Y
            let F₀ := singleReferenceIntegrand f R₀
            (∀ p ∈ Metric.ball 0 ε, Integrable (F₀ p) (W : Measure C(ℝ, ℝ)) ∧
              ∀ R ≥ R₀, Integrable (F R p) (singleProductLaw μ W)) ∧
            TendstoLocallyUniformlyOn
              (fun R p => Complex.log (∫ w, F R p w ∂singleProductLaw μ W))
              (fun p => Complex.log (∫ B, F₀ p B ∂(W : Measure C(ℝ, ℝ))) + L p.1 + H p.2.1)
              atTop (Metric.ball 0 ε))
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∃ ε > (0 : ℝ),
      TendstoLocallyUniformlyOn
        (fun (R : ℕ) p => ∫ w, singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
          (singleForwardMaximum t ht f univ w).toReal p ∂singleProductLaw μ W)
        (fun p => Complex.exp (t * (p.1 ^ 3 + p.2 ^ 3) / 3) *
          ∫ B, singleDiagonalIntegrand (wedgeRadius f) (B (-wedgeRadius f)) (B (wedgeRadius f))
            (centeredWedgeMaximum f B) p ∂(W : Measure C(ℝ, ℝ)))
        atTop (Metric.ball 0 ε) := by
  obtain ⟨Y, _, _, hY, ε, R₀, L, H, hε, hR₀, hL0, hH0, hL, hH, _, hlim⟩ :=
    h_exists_single_endpoint_split μ hμ W hW t ht f
  obtain ⟨b, hb, hbε, hLc, hHc⟩ :=
    single_cubic_endpoint_factors μ hμ W hW t ht f Y R₀ hε hL0 hH0 hL hH hlim
  obtain ⟨Z, _, _, hZ, d, N, _, hd, _, _, _, hN, _⟩ :=
    exists_single_generating_limit μ hμ W hW t ht f
  obtain ⟨U, _, _, hU, hduality⟩ := ae_single_duality μ hμ.2.2.2.2.2 W hW t ht
  obtain ⟨r, hr, href⟩ := cubic_reference_diagonal_ne_zero W hW f R₀ hR₀.le
  let a := min r (min b d / 2)
  have ha : 0 < a := lt_min hr (half_pos (lt_min hb hd))
  have har : a ≤ r := min_le_left _ _
  have hab : 2 * a ≤ b := by
    have h := min_le_right r (min b d / 2)
    linarith only [h, min_le_left b d]
  have had : 2 * a ≤ d := by
    have h := min_le_right r (min b d / 2)
    linarith only [h, min_le_right b d]
  let D := Metric.ball (0 : ℂ × ℂ) a
  let F (R : ℕ) (p : ℂ × ℂ) :=
    ∫ w, singleGeneratingIntegrand t ht f Y R (cubicDiagonalParameters p) w ∂singleProductLaw μ W
  have hz : Y =ᵐ[singleProductLaw μ W] Z := cubic_centered_path_eq μ W t ht Y Z hY hZ
  have hnear : ∀ᶠ R in atTop, ∀ p ∈ D, ‖F R p - 1‖ < 1 / 2 := by
    filter_upwards [eventually_ge_atTop N] with R hR p hp
    have he : F R p =
        ∫ w, singleGeneratingIntegrand t ht f Z R (cubicDiagonalParameters p) w ∂singleProductLaw μ W :=
      integral_congr_ae (hz.mono fun w hw => by rw [singleGeneratingIntegrand,
        singleGeneratingIntegrand, hw])
    rw [he]
    exact (hN R hR _ (cubic_diagonal_mapsTo had hp)).2
  have hdiag := hlim.comp (t := D) cubicDiagonalParameters
    (cubic_diagonal_mapsTo (hab.trans hbε)) (by unfold cubicDiagonalParameters; fun_prop)
  have hexp := cubic_exp_locallyUniformly hdiag hnear
  refine ⟨a, ha, ?_⟩
  have hy : Y =ᵐ[singleProductLaw μ W] U := cubic_centered_path_eq μ W t ht Y U hY hU
  have hforward (R : ℕ) (p : ℂ × ℂ) :
      F R p = ∫ w, singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
        (singleForwardMaximum t ht f univ w).toReal p ∂singleProductLaw μ W := by
    apply integral_congr_ae
    filter_upwards [hy, hduality f] with w hw hm
    rw [hm, EReal.toReal_coe]
    unfold singleGeneratingIntegrand singleDiagonalIntegrand singleEndpointExponent
      cubicDiagonalParameters
    rw [hw]
    push_cast
    congr 1
    ring
  refine (hexp.congr (fun R p _ => hforward R p)).congr_right ?_
  intro p hp
  have hp' : ‖p.1‖ < a ∧ ‖p.2‖ < a := by
    simpa only [D, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using hp
  have hb₁ : p.1 ∈ Metric.ball 0 b :=
    Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith only [hp'.1, hab, ha])
  have hb₂ : p.2 ∈ Metric.ball 0 b :=
    Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith only [hp'.2, hab, ha])
  have hn := href p (Metric.ball_subset_ball har hp)
  have hrefR := (single_reference_independent_radius W hW f R₀ (wedgeRadius f)
    hR₀.le le_rfl (cubicDiagonalParameters p)).2
  simp only [Function.comp_def, cubicDiagonalParameters, Complex.exp_add, hLc hb₁, hHc hb₂]
  change Complex.exp (Complex.log (∫ B, singleReferenceIntegrand f R₀
      (cubicDiagonalParameters p) B ∂(W : Measure C(ℝ, ℝ)))) * _ * _ = _
  rw [Complex.exp_log hn, mul_assoc, ← Complex.exp_add, mul_comm, hrefR]
  congr 1
  · congr 1
    ring

end FPPFluctuations.Landscape.Single

end
