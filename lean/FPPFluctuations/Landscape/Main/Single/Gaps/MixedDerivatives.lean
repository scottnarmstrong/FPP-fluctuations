module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
import FPPFluctuations.Landscape.Main.Single.Gaps.TermExpansion
import FPPFluctuations.Landscape.Main.Single.Dual.Identity
import FPPFluctuations.Landscape.Main.Single.Backward.Center
import FPPFluctuations.Landscape.Main.Single.Stabilize.Compare

/-! Mixed Taylor derivatives of the normalized generating logarithm (ls:325–363). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem gap_reference_measurable (f : FiniteWedge) (R : ℕ) (i : Fin 3) :
    Measurable (fun B => singleGapReferenceEntry f R B i) := by
  fin_cases i
  · exact ContinuousMap.measurable_eval (-(R : ℝ))
  · exact ContinuousMap.measurable_eval (R : ℝ)
  · exact measurable_single_stabilize_maximum f

private theorem gap_correction_measurable (t : ℝ) (ht : 0 < t) (R : ℕ) (i : Fin 3) :
    Measurable (fun w => singleGapCorrection R (singleGapHeight t ht w) i) := by
  fin_cases i
  · exact measurable_singleGapHeight t ht (-(R : ℝ))
  · exact measurable_singleGapHeight t ht (R : ℝ)
  · exact measurable_const

private theorem gap_reference_exp (f : FiniteWedge) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (R : ℕ) {c : ℝ} (hc : c ≤ 8) (i : Fin 3) :
    Integrable (fun B => Real.exp (c * |singleGapReferenceEntry f R B i|))
      (W : Measure C(ℝ, ℝ)) := by
  fin_cases i
  · exact (single_stabilize_brownian_exp W hW (-(R : ℝ)) c).1
  · exact (single_stabilize_brownian_exp W hW (R : ℝ) c).1
  · exact single_gap_exp_mono (measurable_single_stabilize_maximum f) hc
      (single_stabilize_maximum_exp W hW f)

private theorem gap_derivative_eq_cumulant_sub (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3)
    (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y)
    (hlaw : (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)))
    (hback : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      Y w x = w.2 x - w.2 0 - (singleGapHeight t ht w x - singleGapHeight t ht w 0)) (R : ℕ) :
    iteratedFDeriv ℂ n
      (fun p => Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W) -
        Complex.log (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ)))) 0
      (fun i => (if a i = 0 then 1 else 0, if a i = 1 then 1 else 0, if a i = 2 then 1 else 0)) =
    (↑(singleGapCumulant (singleProductLaw μ W)
      (fun i w => singleGapReferenceEntry f R (Y w) (a i) +
        singleGapCorrection R (singleGapHeight t ht w) (a i)) -
      singleGapCumulant (singleProductLaw μ W) (fun i w => singleGapReferenceEntry f R (Y w) (a i))) : ℂ) := by
  let P := singleProductLaw μ W
  let : IsProbabilityMeasure P := by dsimp [P, singleProductLaw]; infer_instance
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hpres : MeasurePreserving Y P (W : Measure C(ℝ, ℝ)) := ⟨hY, hlaw⟩
  let X (i : Fin 3) (w : BrownianField) := singleGapReferenceEntry f R (Y w) i
  let D (i : Fin 3) (w : BrownianField) := singleGapCorrection R (singleGapHeight t ht w) i
  let Z (i : Fin 3) (w : BrownianField) := X i w + D i w
  have hX (i) : Measurable (X i) := (gap_reference_measurable f R i).comp hY
  have hD (i) : Measurable (D i) := gap_correction_measurable t ht R i
  have hZ (i) : Measurable (Z i) := (hX i).add (hD i)
  obtain ⟨c, _, hc, _, hh⟩ := single_stabilize_abs_height_moment μ hμ W hW t ht
  let d := min c 8
  have hd : 0 < d := lt_min hc (by norm_num)
  have hXD (i) : Integrable (fun w => Real.exp (d * |X i w|)) P :=
    hpres.integrable_comp_of_integrable (gap_reference_exp f W hW R (min_le_right _ _) i)
  have hDD (i) : Integrable (fun w => Real.exp (d * |D i w|)) P := by
    fin_cases i
    · exact single_gap_exp_mono (measurable_singleGapHeight t ht (-(R : ℝ))) (min_le_left _ _)
        (hh (-(R : ℝ))).1
    · exact single_gap_exp_mono (measurable_singleGapHeight t ht (R : ℝ)) (min_le_left _ _)
        (hh (R : ℝ)).1
    · exact integrable_const (μ := P) (Real.exp (d * |(0 : ℝ)|))
  have hZD (i) : Integrable (fun w => Real.exp ((d / 2) * |Z i w|)) P :=
    single_gap_exp_add hd (hX i) (hD i) (hXD i) (hDD i)
  let q (p : SingleParameters) : ℂ := -(R : ℂ) * (p.1 ^ 2 + p.2.1 ^ 2)
  have hq : ContinuousAt q 0 := by unfold q; fun_prop
  have hq0 : q 0 = 0 := by simp [q]
  have hleft (p : SingleParameters) :
      (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂P) =
        ∫ w, Complex.exp (p.1 * (Z 0 w : ℂ) + p.2.1 * (Z 1 w : ℂ) +
          p.2.2 * (Z 2 w : ℂ) + q p) ∂P := by
    apply integral_congr_ae
    filter_upwards [hback, ae_single_path_zero μ W hW] with w hw h0
    have hL : Y w (-(R : ℝ)) + singleGapHeight t ht w (-(R : ℝ)) =
        w.2 (-(R : ℝ)) + singleGapHeight t ht w 0 := by rw [hw, h0]; ring
    have hR : Y w (R : ℝ) + singleGapHeight t ht w (R : ℝ) =
        w.2 (R : ℝ) + singleGapHeight t ht w 0 := by rw [hw, h0]; ring
    change Complex.exp (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R)
      (singleGapHeight t ht w 0) (centeredWedgeMaximum f (Y w)) p) =
      Complex.exp (p.1 * (↑(Y w (-(R : ℝ)) + singleGapHeight t ht w (-(R : ℝ))) : ℂ) +
        p.2.1 * (↑(Y w (R : ℝ) + singleGapHeight t ht w (R : ℝ)) : ℂ) +
        p.2.2 * (↑(centeredWedgeMaximum f (Y w) + 0) : ℂ) + q p)
    rw [hL, hR, add_zero]
    congr 1
    simp only [singleEndpointExponent, q, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  have hright (p : SingleParameters) :
      (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ))) =
        ∫ w, Complex.exp (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) +
          p.2.2 * (X 2 w : ℂ) + q p) ∂P := by
    let F (B : C(ℝ, ℝ)) := singleReferenceIntegrand f R p B
    have hF : Measurable F := by
      unfold F singleReferenceIntegrand singleEndpointExponent
      apply Complex.continuous_exp.measurable.comp
      have hB (x : ℝ) : Measurable (fun B : C(ℝ, ℝ) => (B x : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (ContinuousMap.measurable_eval x)
      have hM : Measurable (fun B : C(ℝ, ℝ) => (centeredWedgeMaximum f B : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_single_stabilize_maximum f)
      exact (((((hB _).const_mul p.1).add ((hB _).const_mul p.2.1)).sub measurable_const).add
        measurable_const).add (hM.const_mul p.2.2)
    rw [← hpres.map_eq, integral_map hY.aemeasurable hF.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with w
    change Complex.exp (singleEndpointExponent R (Y w (-R)) (Y w R) 0
      (centeredWedgeMaximum f (Y w)) p) =
      Complex.exp (p.1 * (Y w (-R) : ℂ) + p.2.1 * (Y w R : ℂ) +
        p.2.2 * (centeredWedgeMaximum f (Y w) : ℂ) + q p)
    congr 1
    simp only [q, singleEndpointExponent, Complex.ofReal_zero, mul_zero, add_zero,
      Complex.ofReal_natCast]
    ring
  have heq : (fun p => Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂P) -
      Complex.log (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ)))) = (fun p =>
      Complex.log (∫ w, Complex.exp (p.1 * (Z 0 w : ℂ) + p.2.1 * (Z 1 w : ℂ) +
        p.2.2 * (Z 2 w : ℂ) + q p) ∂P) -
      Complex.log (∫ w, Complex.exp (p.1 * (X 0 w : ℂ) + p.2.1 * (X 1 w : ℂ) +
        p.2.2 * (X 2 w : ℂ) + q p) ∂P)) := by
    funext p
    rw [hleft, hright]
  change iteratedFDeriv ℂ n
      (fun p => Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂P) -
        Complex.log (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ)))) 0 _ =
    (↑(singleGapCumulant P (fun i => Z (a i)) - singleGapCumulant P (fun i => X (a i))) : ℂ)
  rw [heq, Complex.ofReal_sub]
  exact single_gap_derivative_sub P hn a Z X hZ hX
    ⟨_, by positivity, single_gap_exp_sum P Z hZ (half_pos hd) hZD⟩
    ⟨_, by positivity, single_gap_exp_sum P X hX hd hXD⟩
    ⟨_, by positivity, single_gap_exp_sum P (fun i => Z (a i)) (fun i => hZ (a i))
      (half_pos hd) (fun i => hZD (a i))⟩
    ⟨_, by positivity, single_gap_exp_sum P (fun i => X (a i)) (fun i => hX (a i))
      hd (fun i => hXD (a i))⟩ q hq hq0

/-- Mixed Taylor derivatives of the generating logarithm minus its reference (ls:325–363). -/
theorem tendsto_single_mixed_derivative_zero (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    {n : ℕ} (a : Fin n → Fin 3)
    (hmixed : ∃ i j, a i ≠ a j) :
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
        atTop (𝓝 0) := by
  obtain ⟨Y, hY, hlaw, hglb, _⟩ := ae_single_duality μ hμ.2.2.2.2.2 W hW t ht
  refine ⟨Y, hY, hlaw, hglb, ?_⟩
  have hn : 0 < n := by obtain ⟨i, _, _⟩ := hmixed; exact Nat.zero_lt_of_lt i.isLt
  have hback := single_gap_backward_identity μ W hW t ht Y hglb
  have hlim := single_gap_tendsto_cumulant_sub μ hμ W hW t ht f hn a Y hY hlaw hback hmixed
  have hcont : ContinuousAt (fun x : ℝ => (x : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have h := hcont.tendsto.comp hlim
  simpa only [Function.comp_def, Complex.ofReal_zero,
    ← gap_derivative_eq_cumulant_sub μ hμ W hW t ht f hn a Y hY hlaw hback] using h

end FPPFluctuations.Landscape.Single

end
