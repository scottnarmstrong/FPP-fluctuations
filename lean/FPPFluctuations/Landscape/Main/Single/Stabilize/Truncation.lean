module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
import FPPFluctuations.Landscape.Main.Single.Localize.Localization
import FPPFluctuations.Landscape.Main.Single.Positive.Moment
import FPPFluctuations.Landscape.Main.Single.Negative.NegativeMoment

/-! A common spatial restriction and clipping for the central readouts at ls:321. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem single_stabilize_site_bound (f : FiniteWedge) (x : f.sites) :
    |(x : ℝ)| ≤ wedgeRadius f := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs x.property))

noncomputable def singleClippedHeight (t : ℝ) (ht : 0 < t) (R x : ℝ)
    (w : BrownianField) : ℝ :=
  max (-R ^ 2) (min (R ^ 2) (heightChange t ht (Icc (-R) R) 0 x w).toReal)

theorem measurable_singleClippedHeight (t : ℝ) (ht : 0 < t) (R x : ℝ) :
    Measurable (singleClippedHeight t ht R x) :=
  measurable_const.max (measurable_const.min
    (measurable_heightChange t ht (Icc (-R) R) 0 x).ereal_toReal)

theorem abs_singleClippedHeight_le (t : ℝ) (ht : 0 < t) (R x : ℝ) (w : BrownianField) :
    |singleClippedHeight t ht R x w| ≤ R ^ 2 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by nlinarith only [sq_nonneg R]) (min_le_left _ _)⟩

noncomputable def singleClippedMaximum (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (R : ℝ)
    (w : BrownianField) : ℝ :=
  f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) fun x =>
    f.height x - (w.2 x - singleClippedHeight t ht R x w + singleClippedHeight t ht R 0 w)

theorem measurable_singleClippedMaximum (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (R : ℝ) :
    Measurable (singleClippedMaximum t ht f R) := by
  unfold singleClippedMaximum
  have hm (x : f.sites) : Measurable (fun w : BrownianField =>
      f.height x - (w.2 x - singleClippedHeight t ht R x w + singleClippedHeight t ht R 0 w)) :=
    measurable_const.sub ((((ContinuousMap.measurable_eval (x : ℝ)).comp measurable_snd).sub
      (measurable_singleClippedHeight t ht R x)).add (measurable_singleClippedHeight t ht R 0))
  let v (x : f.sites) (w : BrownianField) :=
    f.height x - (w.2 x - singleClippedHeight t ht R x w + singleClippedHeight t ht R 0 w)
  let hn := Finset.attach_nonempty_iff.mpr f.nonempty
  have he : f.sites.attach.sup' hn v = (fun w => f.sites.attach.sup' hn (fun x => v x w)) :=
    funext (Finset.sup'_apply hn v)
  rw [← he]
  exact Finset.measurable_sup' hn fun x _ => hm x

/-- The window radius and the endpoint radius are separate so a single restriction
can be used for both generating integrands. -/
noncomputable def singleClippedIntegrand (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (R S : ℝ) (p : SingleParameters) (w : BrownianField) : ℂ :=
  Complex.exp (singleEndpointExponent S (w.2 (-S)) (w.2 S)
    (singleClippedHeight t ht R 0 w) (singleClippedMaximum t ht f R w) p)

theorem measurable_singleClippedIntegrand (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (R S : ℝ) (p : SingleParameters) :
    Measurable (singleClippedIntegrand t ht f R S p) := by
  have heval (x : ℝ) : Measurable (fun w : BrownianField => w.2 x) :=
    (ContinuousMap.measurable_eval x).comp measurable_snd
  have hd := measurable_singleClippedHeight t ht R 0
  have hm := measurable_singleClippedMaximum t ht f R
  unfold singleClippedIntegrand singleEndpointExponent
  exact Complex.continuous_exp.measurable.comp (by fun_prop)

theorem single_clippedIntegrand_eq (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (Y : BrownianField → C(ℝ, ℝ)) (R : ℝ) (S : ℕ) (p : SingleParameters) (w : BrownianField)
    (hY : ∀ x : ℝ, Y w x = w.2 x - (heightChange t ht univ 0 x w).toReal +
      (heightChange t ht univ 0 0 w).toReal)
    (hzero : singleClippedHeight t ht R 0 w = (heightChange t ht univ 0 0 w).toReal)
    (hsites : ∀ x : f.sites,
      singleClippedHeight t ht R x w = (heightChange t ht univ 0 x w).toReal) :
    singleClippedIntegrand t ht f R S p w = singleGeneratingIntegrand t ht f Y S p w := by
  have hm : singleClippedMaximum t ht f R w = centeredWedgeMaximum f (Y w) := by
    unfold singleClippedMaximum centeredWedgeMaximum
    congr 1
    funext x
    rw [hsites x, hzero, hY]
  rw [singleClippedIntegrand, singleGeneratingIntegrand, hzero, hm]

private theorem stabilize_height_mono (t : ℝ) (ht : 0 < t) (x : ℝ) (w : BrownianField)
    {A B : Set ℝ} (h : A ⊆ B) : heightChange t ht A 0 x w ≤ heightChange t ht B 0 x w := by
  unfold heightChange
  exact iSup_le fun z => le_iSup_of_le (i := ⟨z, h z.property⟩) le_rfl

theorem single_stabilize_abs_height_moment (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x : ℝ,
      Integrable (fun w => Real.exp (a * |(heightChange t ht univ 0 x w).toReal|))
        (singleProductLaw μ W) ∧
      (∫ w, Real.exp (a * |(heightChange t ht univ 0 x w).toReal|)
        ∂singleProductLaw μ W) ≤ A := by
  obtain ⟨a, N, ha, hN, hneg⟩ := single_heightChange_negative_moment μ hμ W hW t ht
  obtain ⟨P, hP, hpos⟩ := single_heightChange_positive_moments μ hμ.2.2.2.1 W hW t ht a ha
  refine ⟨a, P + N, ha, add_pos hP hN, fun x => ?_⟩
  let d (w : BrownianField) := (heightChange t ht univ 0 x w).toReal
  let G (w : BrownianField) := Real.exp (a * |d w|)
  let H (w : BrownianField) := Real.exp (a * d w) + Real.exp (-a * d w)
  have hG : Measurable G :=
    (continuous_abs.measurable.comp
      (measurable_heightChange t ht univ 0 x).ereal_toReal |>.const_mul a).exp
  have hle (w : BrownianField) : G w ≤ H w := by
    rcases le_total 0 (d w) with h | h
    · simp only [G, H, abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · simp only [G, H, abs_of_nonpos h, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hH : Integrable H (singleProductLaw μ W) := (hpos x).1.add (hneg x).1
  have hGi : Integrable G (singleProductLaw μ W) := hH.mono' hG.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle w)
  refine ⟨hGi, (integral_mono hGi hH hle).trans ?_⟩
  change (∫ w, (fun w => Real.exp (a * d w)) w + (fun w => Real.exp (-a * d w)) w
    ∂singleProductLaw μ W) ≤ _
  rw [integral_add (hpos x).1 (hneg x).1]
  exact add_le_add (hpos x).2 (hneg x).2

private theorem stabilize_exp_tail {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {d : Ω → ℝ} {a A u : ℝ} (ha : 0 < a)
    (hi : Integrable (fun w => Real.exp (a * |d w|)) ν)
    (hbound : (∫ w, Real.exp (a * |d w|) ∂ν) ≤ A) :
    ν {w | u < |d w|} ≤ ENNReal.ofReal (A * Real.exp (-a * u)) := by
  let g (w : Ω) := Real.exp (a * |d w|)
  let e := ENNReal.ofReal (Real.exp (a * u))
  have hmass : (∫⁻ w, ENNReal.ofReal (g w) ∂ν) ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hbound
  calc
    _ ≤ ν {w | e ≤ ENNReal.ofReal (g w)} := measure_mono fun w hw =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hw) ha.le))
    _ ≤ (∫⁻ w, ENNReal.ofReal (g w) ∂ν) / e :=
      meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable hi.aemeasurable)
        (by positivity) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A / e := ENNReal.div_le_div_right hmass _
    _ = _ := by
      dsimp only [e]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv,
        ← Real.exp_neg, neg_mul]

/-- At every start within half the radius the same window and clipping threshold
give a uniform Gaussian bound. -/
theorem single_stabilize_clipped_height_tail (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ ∀ R ≥ r, ∀ x : ℝ, |x| ≤ R / 2 →
      singleProductLaw μ W {w | singleClippedHeight t ht R x w ≠
        (heightChange t ht univ 0 x w).toReal} ≤ ENNReal.ofReal (C * Real.exp (-c * R ^ 2)) := by
  obtain ⟨r, b, B, hr, hb, hB, hloc⟩ := measure_heightChange_ne_restrict μ hμ W hW t ht
  obtain ⟨a, A, ha, hA, hm⟩ := single_stabilize_abs_height_moment μ hμ W hW t ht
  let c := min (b / 4) a
  refine ⟨2 * r, c, B + A, by positivity, lt_min (by positivity) ha, add_pos hB hA, ?_⟩
  intro R hR x hx
  let D := heightChange t ht univ 0 x
  let S := Icc (x - R / 2) (x + R / 2)
  let E : Set BrownianField := {w | D w ≠ heightChange t ht S 0 x w}
  let F : Set BrownianField := {w | R ^ 2 < |(D w).toReal|}
  have hS : S ⊆ Icc (-R) R := by
    intro z hz
    obtain ⟨hxl, hxu⟩ := abs_le.mp hx
    exact ⟨by linarith only [hz.1, hxl], by linarith only [hz.2, hxu]⟩
  have hsub : {w | singleClippedHeight t ht R x w ≠ (D w).toReal} ⊆ E ∪ F := by
    intro w hw
    by_cases hE : w ∈ E
    · exact Or.inl hE
    by_cases hF : w ∈ F
    · exact Or.inr hF
    exfalso
    have hwin : heightChange t ht (Icc (-R) R) 0 x w = D w := le_antisymm
      (stabilize_height_mono t ht x w (subset_univ _))
      ((not_ne_iff.mp hE).le.trans (stabilize_height_mono t ht x w hS))
    change ¬ R ^ 2 < |(D w).toReal| at hF
    obtain ⟨hl, hu⟩ := abs_le.mp (le_of_not_gt hF)
    exact hw (by simp only [singleClippedHeight, hwin, min_eq_right hu, max_eq_right hl])
  have he : singleProductLaw μ W E ≤ ENNReal.ofReal (B * Real.exp (-(b / 4) * R ^ 2)) := by
    rw [show -(b / 4) * R ^ 2 = -b * (R / 2) ^ 2 by ring]
    exact hloc x (R / 2) (by linarith only [hR])
  have hf := stabilize_exp_tail (u := R ^ 2) ha (hm x).1 (hm x).2
  have hexp (d : ℝ) (hd : c ≤ d) : Real.exp (-d * R ^ 2) ≤ Real.exp (-c * R ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg R))
  calc
    _ ≤ singleProductLaw μ W E + singleProductLaw μ W F :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (B * Real.exp (-(b / 4) * R ^ 2)) +
        ENNReal.ofReal (A * Real.exp (-a * R ^ 2)) := add_le_add he hf
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
      exact ENNReal.ofReal_le_ofReal (add_le_add
        (mul_le_mul_of_nonneg_left (hexp _ (min_le_left _ _)) hB.le)
        (mul_le_mul_of_nonneg_left (hexp _ (min_le_right _ _)) hA.le))

end FPPFluctuations.Landscape.Single

end
