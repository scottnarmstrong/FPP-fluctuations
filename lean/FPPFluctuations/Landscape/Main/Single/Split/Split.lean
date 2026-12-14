module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import FPPFluctuations.Landscape.Main.Single.Split.CompareWitnesses
import FPPFluctuations.Landscape.Main.Single.Split.Coefficients
import FPPFluctuations.Landscape.Main.Single.LogLimit.LogLimit
import FPPFluctuations.Landscape.Main.Single.Reference.Radius
import FPPFluctuations.Landscape.Main.Single.Stabilize.Compare
import FPPFluctuations.Landscape.Main.Single.Analytic.Derivatives
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The analytic endpoint factors in the local generating-function limit (ls:312–317). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private def splitBasis (j : Fin 3) : SingleParameters :=
  (if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0)

private def splitCoord (p : SingleParameters) (j : Fin 3) : ℂ :=
  ![p.1, p.2.1, p.2.2] j

private noncomputable def splitAxis (j : Fin 3) : ℂ →L[ℂ] SingleParameters :=
  ContinuousLinearMap.toSpanSingleton ℂ (splitBasis j)

private theorem splitAxis_apply_zero (z : ℂ) : splitAxis 0 z = (z, 0, 0) := by
  simp [splitAxis, splitBasis, Prod.smul_mk, smul_eq_mul]

private theorem splitAxis_apply_one (z : ℂ) : splitAxis 1 z = (0, z, 0) := by
  simp [splitAxis, splitBasis, Prod.smul_mk, smul_eq_mul]

private theorem splitAxis_apply_two (z : ℂ) : splitAxis 2 z = (0, 0, z) := by
  simp [splitAxis, splitBasis, Prod.smul_mk, smul_eq_mul]

private theorem splitAxis_norm (j : Fin 3) (z : ℂ) : ‖splitAxis j z‖ = ‖z‖ := by
  fin_cases j <;> simp [splitAxis_apply_zero, splitAxis_apply_one, splitAxis_apply_two,
    Prod.norm_def, norm_nonneg]

private theorem splitCoord_norm_le (p : SingleParameters) (j : Fin 3) :
    ‖splitCoord p j‖ ≤ ‖p‖ := by
  fin_cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem split_sum_axis (p : SingleParameters) :
    (∑ j, splitAxis j (splitCoord p j)) = p := by
  rcases p with ⟨x, y, z⟩
  simp [Fin.sum_univ_three, splitCoord, splitAxis_apply_zero, splitAxis_apply_one,
    splitAxis_apply_two, Prod.mk_add_mk]

private theorem split_multilinear_diagonal {n : ℕ} (T : SingleParameters [×(n + 1)]→L[ℂ] ℂ)
    (hT : ∀ a : Fin (n + 1) → Fin 3, (∃ i j, a i ≠ a j) →
      T (fun i => splitBasis (a i)) = 0) (p : SingleParameters) :
    T (fun _ => p) = ∑ j, T (fun _ => splitAxis j (splitCoord p j)) := by
  classical
  let c : Fin 3 → Fin (n + 1) → Fin 3 := fun j _ => j
  let term (a : Fin (n + 1) → Fin 3) := T (fun i => splitAxis (a i) (splitCoord p (a i)))
  have hc : Function.Injective c := fun j k h => congrFun h 0
  have hz (a : Fin (n + 1) → Fin 3) (ha : a ∉ Finset.univ.image c) : term a = 0 := by
    have hm : ∃ i j, a i ≠ a j := by
      by_contra! h
      exact ha (Finset.mem_image.mpr ⟨a 0, Finset.mem_univ _, funext (h 0)⟩)
    change T (fun i => splitCoord p (a i) • splitBasis (a i)) = 0
    rw [T.map_smul_univ, hT a hm, smul_zero]
  calc
    T (fun _ => p) = ∑ a, term a := by
      simpa only [split_sum_axis, term] using
        (T.map_sum (fun (_ : Fin (n + 1)) (j : Fin 3) => splitAxis j (splitCoord p j)))
    _ = ∑ a ∈ Finset.univ.image c, term a :=
      (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hz a ha).symm
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hc h)

private theorem split_eq_sum_axes {D : SingleParameters → ℂ} {r : ℝ} (hr : 0 < r)
    (hD : AnalyticOnNhd ℂ D (Metric.ball 0 r)) (hD0 : D 0 = 0)
    (hmix : ∀ (n : ℕ) (a : Fin n → Fin 3), (∃ i j, a i ≠ a j) →
      iteratedFDeriv ℂ n D 0 (fun i => splitBasis (a i)) = 0) :
    EqOn D (fun p => ∑ j, D (splitAxis j (splitCoord p j))) (Metric.ball 0 r) := by
  have hnorm (p : SingleParameters) (j : Fin 3) : ‖splitAxis j (splitCoord p j)‖ ≤ ‖p‖ := by
    rw [splitAxis_norm]
    exact splitCoord_norm_le p j
  have haxis (j : Fin 3) : AnalyticOnNhd ℂ (fun p => D (splitAxis j (splitCoord p j)))
      (Metric.ball 0 r) := by
    intro p hp
    have hm : splitAxis j (splitCoord p j) ∈ Metric.ball 0 r := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (hnorm p j).trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
    have hc : AnalyticAt ℂ (fun p => splitCoord p j) p := by
      fin_cases j
      · exact analyticAt_fst
      · exact analyticAt_fst.comp analyticAt_snd
      · exact analyticAt_snd.comp analyticAt_snd
    have haj : AnalyticAt ℂ (D ∘ splitAxis j) (splitCoord p j) :=
      (hD _ hm).comp ((splitAxis j).analyticAt _)
    exact haj.comp (f := fun u : SingleParameters => splitCoord u j) hc
  have hsum : AnalyticOnNhd ℂ (fun p => ∑ j, D (splitAxis j (splitCoord p j)))
      (Metric.ball 0 r) := by
    simp only [Fin.sum_univ_three]
    exact ((haxis 0).add (haxis 1)).add (haxis 2)
  apply hD.eqOn_of_preconnected_of_eventuallyEq hsum ((convex_ball (0 : SingleParameters) r).isPreconnected)
    (Metric.mem_ball_self hr)
  filter_upwards [Metric.ball_mem_nhds (0 : SingleParameters) (show 0 < r / 4 by positivity)]
    with p hp
  have hsub : Metric.closedBall (0 : SingleParameters) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith only [hr])
  have hp' : 2 * ‖p‖ ≤ r / 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hp
    linarith only [hp]
  have hsumAt (v : SingleParameters) (hv : 2 * ‖v‖ ≤ r / 2) :
      HasSum (fun m => singleTaylorCoeff D 0 m (fun _ => v)) (D v) := by
    simpa only [zero_add] using single_hasSum_taylorCoeff hD (by positivity) hsub hv
  have hs (j : Fin 3) := hsumAt (splitAxis j (splitCoord p j))
    ((mul_le_mul_of_nonneg_left (hnorm p j) (by norm_num)).trans hp')
  have h := ((hs 0).add (hs 1)).add (hs 2)
  have hseries : HasSum
      (fun m => ∑ j, singleTaylorCoeff D 0 m (fun _ => splitAxis j (splitCoord p j)))
      (∑ j, D (splitAxis j (splitCoord p j))) := by
    simpa only [Fin.sum_univ_three, Pi.add_apply, add_assoc] using h
  refine (hsumAt p hp').unique (hseries.congr_fun fun m => ?_)
  cases m with
  | zero =>
    simp [singleTaylorCoeff, iteratedFDeriv_zero_apply, hD0]
  | succ n =>
    apply split_multilinear_diagonal _ _ p
    intro a ha
    rw [singleTaylorCoeff, smul_apply, hmix _ a ha, smul_zero]

private def splitQuadratic (R : ℝ) (p : SingleParameters) : ℂ :=
  -(R : ℂ) * (p.1 ^ 2 + p.2.1 ^ 2)

private theorem splitQuadratic_analytic (R : ℝ) :
    AnalyticOnNhd ℂ (splitQuadratic R) univ := by
  intro p _
  exact analyticAt_const.mul ((analyticAt_fst.pow 2).add ((analyticAt_fst.comp analyticAt_snd).pow 2))

private theorem split_analytic_generating
    (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y) (R : ℕ)
    {r : ℝ≥0} (hr : 0 < r)
    (hi : ∀ p ∈ Metric.closedBall 0 (r : ℝ),
      Integrable (singleGeneratingIntegrand t ht f Y R p) (singleProductLaw μ W)) :
    AnalyticOnNhd ℂ (fun p => ∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W)
      (Metric.ball 0 (r : ℝ)) := by
  let d (w : BrownianField) := (heightChange t ht univ 0 0 w).toReal
  let a (w : BrownianField) : ℝ × ℝ × ℝ :=
    (w.2 (-(R : ℝ)) + d w, w.2 R + d w, centeredWedgeMaximum f (Y w))
  have hd : Measurable d := (measurable_heightChange t ht univ 0 0).ereal_toReal
  have hw (z : ℝ) : Measurable (fun w : BrownianField => w.2 z) :=
    (ContinuousMap.measurable_eval z).comp measurable_snd
  have ha : Measurable a := ((hw _).add hd).prodMk
    (((hw _).add hd).prodMk ((measurable_single_stabilize_maximum f).comp hY))
  have he (p : SingleParameters) (w : BrownianField) :
      Complex.exp ((a w).1 * p.1 + (a w).2.1 * p.2.1 + (a w).2.2 * p.2.2 + splitQuadratic R p) =
        singleGeneratingIntegrand t ht f Y R p w := by
    simp only [a, d, splitQuadratic, singleGeneratingIntegrand, singleEndpointExponent,
      Complex.ofReal_add]
    congr 1
    ring
  simpa only [he] using single_split_analytic_mean a ha _ (splitQuadratic_analytic R) hr
    (fun p hp => by simpa only [he] using hi p hp)

private theorem split_analytic_reference
    (W : ProbabilityMeasure C(ℝ, ℝ)) (f : FiniteWedge) (R : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hi : ∀ p, Integrable (singleReferenceIntegrand f R p) (W : Measure C(ℝ, ℝ))) :
    AnalyticOnNhd ℂ (fun p => ∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ)))
      (Metric.ball 0 (r : ℝ)) := by
  let a (B : C(ℝ, ℝ)) : ℝ × ℝ × ℝ := (B (-R), B R, centeredWedgeMaximum f B)
  have ha : Measurable a := (ContinuousMap.measurable_eval _).prodMk
    ((ContinuousMap.measurable_eval _).prodMk (measurable_single_stabilize_maximum f))
  have he (p : SingleParameters) (B : C(ℝ, ℝ)) :
      Complex.exp ((a B).1 * p.1 + (a B).2.1 * p.2.1 + (a B).2.2 * p.2.2 + splitQuadratic R p) =
        singleReferenceIntegrand f R p B := by
    simp only [a, splitQuadratic, singleReferenceIntegrand, singleEndpointExponent,
      Complex.ofReal_zero, mul_zero, add_zero]
    congr 1
    ring
  simpa only [he] using single_split_analytic_mean a ha _ (splitQuadratic_analytic R) hr
    (fun p _ => by simpa only [he] using hi p)

private theorem split_clog_of_near_one {z : ℂ} (hz : ‖z - 1‖ < 1 / 2) :
    z ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hz]))

/-- Lemma lem:split with the original and centered-input logarithms (ls:312–317),
conditional on the mixed derivative limit. -/
theorem exists_single_endpoint_split_of_inputs
    (h_tendsto_single_mixed_derivative_zero : ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    {n : ℕ} (a : Fin n → Fin 3)
    (_hmixed : ∃ i j, a i ≠ a j),
    ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
      (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
      (∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
        IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
          (Y w x - (heightChange t ht univ 0 0 w).toReal)) ∧
      Tendsto (fun R =>
        iteratedFDeriv ℂ n
          (fun p => Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W) -
            Complex.log (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ)))) 0
          (fun i => (if a i = 0 then 1 else 0, if a i = 1 then 1 else 0, if a i = 2 then 1 else 0)))
        atTop (𝓝 0))
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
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
          atTop (Metric.ball 0 ε) := by
  obtain ⟨Y, hY, hLaw, hback, ε, N, G, hε, hN, hG0, hG, hi, hlim⟩ :=
    exists_single_generating_limit μ hμ W hW t ht f
  let r : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hr : 0 < r := by change 0 < ε / 2; positivity
  have hsub : Metric.closedBall (0 : SingleParameters) (r : ℝ) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith only [hε])
  have hball : Metric.ball (0 : SingleParameters) (r : ℝ) ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_closedBall.trans hsub
  let V (p : SingleParameters) :=
    ∫ B, singleReferenceIntegrand f N p B ∂(W : Measure C(ℝ, ℝ))
  have href (R : ℕ) (hR : N ≤ R) (p : SingleParameters) :=
    single_reference_independent_radius W hW f (R : ℝ) N
      (hN.le.trans (by exact_mod_cast hR)) hN.le p
  have hiV (p : SingleParameters) :
      Integrable (singleReferenceIntegrand f N p) (W : Measure C(ℝ, ℝ)) :=
    (href N le_rfl p).1
  have hV : AnalyticOnNhd ℂ V (Metric.ball 0 (r : ℝ)) := split_analytic_reference W f N hr hiV
  have hV0 : V 0 = 1 := by
    simp [V, singleReferenceIntegrand, singleEndpointExponent]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    (hV 0 (Metric.mem_ball_self (NNReal.coe_pos.mpr hr))).continuousAt (1 / 2) (by norm_num)
  let s := min (r : ℝ) δ
  have hs : 0 < s := lt_min (NNReal.coe_pos.mpr hr) hδ
  have hsr : Metric.ball (0 : SingleParameters) s ⊆ Metric.ball 0 (r : ℝ) :=
    Metric.ball_subset_ball (min_le_left _ _)
  let D (p : SingleParameters) := G p - Complex.log (V p)
  let F (R : ℕ) (p : SingleParameters) :=
    Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W)
  have hlogV : AnalyticOnNhd ℂ (Complex.log ∘ V) (Metric.ball 0 s) := by
    intro p hp
    have hd := hnear (Metric.ball_subset_ball (min_le_right (r : ℝ) δ) hp)
    rw [hV0, dist_eq_norm] at hd
    exact (hV p (hsr hp)).clog (split_clog_of_near_one hd)
  have hD : AnalyticOnNhd ℂ D (Metric.ball 0 s) := (hG.mono (hsr.trans hball)).sub hlogV
  have hD0 : D 0 = 0 := by simp [D, hG0, hV0]
  have hF (R : ℕ) (hR : N ≤ R) : AnalyticOnNhd ℂ (F R) (Metric.ball 0 s) := by
    have ha := split_analytic_generating μ W t ht f Y hY R hr
      (fun p hp => (hi R hR p (hsub hp)).1)
    intro p hp
    exact (ha p (hsr hp)).clog (split_clog_of_near_one (hi R hR p (hball (hsr hp))).2)
  have hlimD : TendstoLocallyUniformlyOn (fun R p => F R p - Complex.log (V p)) D
      atTop (Metric.ball 0 s) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη p hp
    obtain ⟨u, hu, hconv⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
      (hlim.mono (hsr.trans hball)) η hη p hp
    refine ⟨u, hu, ?_⟩
    filter_upwards [hconv] with R hR z hz
    simpa only [D, dist_sub_right] using hR z hz
  have hmix (n : ℕ) (a : Fin n → Fin 3) (hm : ∃ i j, a i ≠ a j) :
      iteratedFDeriv ℂ n D 0 (fun i => splitBasis (a i)) = 0 := by
    obtain ⟨Z, _, _, hbackZ, hgap⟩ :=
      h_tendsto_single_mixed_derivative_zero μ hμ W hW t ht f a hm
    have he := single_split_path_ae_eq μ W t ht hback hbackZ
    have hlim' := single_split_tendsto_derivative hs
      (F := fun R p => F R p - Complex.log (V p))
      (by filter_upwards [eventually_ge_atTop N] with R hR
          exact (hF R hR).sub hlogV) hD hlimD n (fun i => splitBasis (a i))
    apply tendsto_nhds_unique hlim'
    apply hgap.congr'
    filter_upwards [eventually_ge_atTop N] with R hR
    have heq : (fun p =>
          Complex.log (∫ w, singleGeneratingIntegrand t ht f Z R p w ∂singleProductLaw μ W) -
          Complex.log (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ)))) =
        (fun p => F R p - Complex.log (V p)) := by
      funext p
      have hgen : (∫ w, singleGeneratingIntegrand t ht f Z R p w ∂singleProductLaw μ W) =
          ∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W := by
        apply integral_congr_ae
        filter_upwards [he] with w hw
        simp only [singleGeneratingIntegrand, hw]
      rw [hgen, (href R hR p).2]
    rw [heq]
    rfl
  have hcentral (z : ℂ) (hz : (0, 0, z) ∈ Metric.ball (0 : SingleParameters) s) :
      D (0, 0, z) = 0 := by
    have he (R : ℕ) : F R (0, 0, z) - Complex.log (V (0, 0, z)) = 0 := by
      dsimp only [F, V]
      rw [single_split_central_mean μ W t ht f hY hLaw
        (measurable_single_stabilize_maximum f) R N z, sub_self]
    have h := hlimD.tendsto_at hz
    simp only [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let L : ℂ → ℂ := D ∘ splitAxis 0
  let H : ℂ → ℂ := D ∘ splitAxis 1
  have han (j : Fin 3) : AnalyticOnNhd ℂ (D ∘ splitAxis j) (Metric.ball 0 s) := by
    intro z hz
    have hmem : splitAxis j z ∈ Metric.ball 0 s := by
      simpa only [Metric.mem_ball, dist_zero_right, splitAxis_norm] using hz
    exact (hD _ hmem).comp ((splitAxis j).analyticAt z)
  refine ⟨Y, hY, hLaw, hback, s, N, L, H, hs, hN, ?_, ?_, han 0, han 1, ?_, ?_⟩
  · simp [L, hD0]
  · simp [H, hD0]
  · exact fun p hp => ⟨hiV p, fun R hR => (hi R hR p (hball (hsr hp))).1⟩
  · apply (hlim.mono (hsr.trans hball)).congr_right
    intro p hp
    have hpz : (0, 0, p.2.2) ∈ Metric.ball (0 : SingleParameters) s := by
      have hn := splitCoord_norm_le p 2
      change ‖p.2.2‖ ≤ ‖p‖ at hn
      rw [Metric.mem_ball, dist_zero_right] at hp ⊢
      simpa [Prod.norm_def, norm_nonneg] using hn.trans_lt hp
    have h := split_eq_sum_axes hs hD hD0 hmix hp
    change D p = ∑ j, D (splitAxis j (splitCoord p j)) at h
    rw [Fin.sum_univ_three] at h
    change D p = D (splitAxis 0 p.1) + D (splitAxis 1 p.2.1) + D (splitAxis 2 p.2.2) at h
    rw [splitAxis_apply_zero, splitAxis_apply_one, splitAxis_apply_two, hcentral _ hpz, add_zero] at h
    change G p = Complex.log (V p) + L p.1 + H p.2.1
    simp only [L, H, Function.comp_apply, splitAxis_apply_zero, splitAxis_apply_one]
    dsimp only [D] at h
    linear_combination h

end FPPFluctuations.Landscape.Single

end
