module

public import FPPFluctuations.Landscape.Main.Single.Stabilize.Truncation
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Window.Independence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases

/-! The two exterior increments have normalized complex mean one at ls:321. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem stabilize_endpoint_mean {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (s t : ℝ) (z : ℂ) :
    (∫ B : C(ℝ, ℝ), Complex.exp (z * (B t - B s) - (|t - s| : ℝ) * z ^ 2)
        ∂(W : Measure C(ℝ, ℝ))) = 1 := by
  have hg := complexMGF_gaussianReal (Brownian.hasLaw_increment hW s t) z
  have hcast : ((↑(2 * Real.toNNReal |t - s|) : ℝ≥0) : ℂ) = (2 : ℂ) * (|t - s| : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (abs_nonneg _)]
  rw [hcast, zero_mul, Complex.ofReal_zero, mul_zero, zero_add] at hg
  have he : (2 : ℂ) * (|t - s| : ℝ) * z ^ 2 / 2 = (|t - s| : ℝ) * z ^ 2 := by ring
  rw [he] at hg
  simp_rw [← Complex.ofReal_sub, sub_eq_add_neg, Complex.exp_add]
  rw [integral_mul_const]
  change complexMGF (fun B : C(ℝ, ℝ) ↦ B t - B s) (W : Measure C(ℝ, ℝ)) z *
    Complex.exp (-((|t - s| : ℝ) * z ^ 2)) = 1
  rw [hg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private def stabilize_window_coord (s t x : ℝ) (hx : s ≤ x ∧ x ≤ t) :
    Icc (0 : ℝ) (Real.toNNReal (t - s) : ℝ) :=
  ⟨x - s, sub_nonneg.mpr hx.1,
    (sub_le_sub_right hx.2 s).trans (Real.le_coe_toNNReal _)⟩

private theorem stabilize_window_eval (s t x : ℝ) (hx : s ≤ x ∧ x ≤ t) (B : C(ℝ, ℝ)) :
    Brownian.window s (Real.toNNReal (t - s)) B (stabilize_window_coord s t x hx) =
      B x - B s := by
  change B (s + (x - s)) - B s = _
  rw [show s + (x - s) = x by ring]

private def stabilize_clamp {R : ℝ} (hR : 0 ≤ R) :
    C(ℝ, Icc (0 : ℝ) (Real.toNNReal (R - -R) : ℝ)) :=
  ⟨fun x => ⟨max (-R) (min R x) - -R,
    sub_nonneg.mpr (le_max_left _ _),
    (sub_le_sub_right (max_le (by linarith only [hR]) (min_le_left _ _)) _).trans
      (Real.le_coe_toNNReal _)⟩,
    ((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const).subtype_mk _⟩

private def stabilize_middle_path {R : ℝ} (hR : 0 ≤ R)
    (b : C(Icc (0 : ℝ) (Real.toNNReal (R - -R) : ℝ), ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => b (stabilize_clamp hR x) - b (stabilize_clamp hR 0),
    (b.continuous.comp (stabilize_clamp hR).continuous).sub continuous_const⟩

private theorem continuous_stabilize_middle_path {R : ℝ} (hR : 0 ≤ R) :
    Continuous (stabilize_middle_path hR) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(Icc (0 : ℝ) (Real.toNNReal (R - -R) : ℝ), ℝ) × ℝ =>
    q.1 (stabilize_clamp hR q.2) - q.1 (stabilize_clamp hR 0))
  exact (continuous_fst.eval ((stabilize_clamp hR).continuous.comp continuous_snd)).sub
    ((continuous_eval_const _).comp continuous_fst)

private theorem stabilize_middle_path_eq {R : ℝ} (hR : 0 ≤ R) (B : C(ℝ, ℝ))
    (hB : B 0 = 0) : EqOn
      (stabilize_middle_path hR (Brownian.window (-R) (Real.toNNReal (R - -R)) B)) B
      (Icc (-R) R) := by
  have hc (x : ℝ) (hx : x ∈ Icc (-R) R) :
      stabilize_clamp hR x = stabilize_window_coord (-R) R x hx := by
    apply Subtype.ext
    change max (-R) (min R x) - -R = x - -R
    rw [min_eq_right hx.2, max_eq_right hx.1]
  intro x hx
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR, hR⟩
  let b := Brownian.window (-R) (Real.toNNReal (R - -R)) B
  change b (stabilize_clamp hR x) - b (stabilize_clamp hR 0) = B x
  rw [hc x hx, hc 0 h0]
  dsimp only [b]
  rw [stabilize_window_eval (-R) R x hx B, stabilize_window_eval (-R) R 0 h0 B, hB]
  ring

private theorem stabilize_clipped_middle (τ : ℝ) (hτ : 0 < τ) (f : FiniteWedge)
    (p : SingleParameters) (K : Field) {R : ℝ} (hr : 0 ≤ R) (hR : wedgeRadius f ≤ R)
    (B : C(ℝ, ℝ)) (hB : B 0 = 0) :
    singleClippedIntegrand τ hτ f R R p
      (K, stabilize_middle_path hr (Brownian.window (-R) (Real.toNNReal (R - -R)) B)) =
      singleClippedIntegrand τ hτ f R R p (K, B) := by
  let b := stabilize_middle_path hr (Brownian.window (-R) (Real.toNNReal (R - -R)) B)
  have he : EqOn b B (Icc (-R) R) := stabilize_middle_path_eq hr B hB
  have hd (x : ℝ) (hx : x ∈ Icc (-R) R) :
      singleClippedHeight τ hτ R x (K, b) = singleClippedHeight τ hτ R x (K, B) := by
    unfold singleClippedHeight heightChange
    congr 3
    apply iSup_congr
    intro z
    change ((fieldAt K 0 τ hτ x z - b z + b x - 0 * ((z : ℝ) - x) : ℝ) : EReal) = _
    rw [he z.property, he hx]
  have hzero : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hr, hr⟩
  have hx (x : f.sites) : (x : ℝ) ∈ Icc (-R) R :=
    abs_le.mp ((single_stabilize_site_bound f x).trans hR)
  have hm : singleClippedMaximum τ hτ f R (K, b) = singleClippedMaximum τ hτ f R (K, B) := by
    unfold singleClippedMaximum
    congr 1
    funext x
    change f.height x - (b x - singleClippedHeight τ hτ R x (K, b) +
      singleClippedHeight τ hτ R 0 (K, b)) = _
    rw [he (hx x), hd x (hx x), hd 0 hzero]
  change singleClippedIntegrand τ hτ f R R p (K, b) = _
  unfold singleClippedIntegrand
  change Complex.exp (singleEndpointExponent R (b (-R)) (b R)
    (singleClippedHeight τ hτ R 0 (K, b)) (singleClippedMaximum τ hτ f R (K, b)) p) = _
  rw [he (show -R ∈ Icc (-R) R from ⟨le_rfl, (neg_nonpos.mpr hr).trans hr⟩),
    he (show R ∈ Icc (-R) R from ⟨(neg_nonpos.mpr hr).trans hr, le_rfl⟩), hd 0 hzero, hm]

private noncomputable def stabilize_added_factor (s t : ℝ) (z : ℂ) (B : C(ℝ, ℝ)) : ℂ :=
  Complex.exp (z * (B t - B s) - (|t - s| : ℝ) * z ^ 2)

private theorem stabilize_conditional_compare {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (τ : ℝ) (hτ : 0 < τ) (f : FiniteWedge)
    {R S : ℝ} (hr : 0 ≤ R) (hR : wedgeRadius f ≤ R) (hRS : R ≤ S) (p : SingleParameters)
    (K : Field) :
    (∫ B, singleClippedIntegrand τ hτ f R R p (K, B) ∂(W : Measure C(ℝ, ℝ))) =
      ∫ B, singleClippedIntegrand τ hτ f R S p (K, B) ∂(W : Measure C(ℝ, ℝ)) := by
  let μ : Measure C(ℝ, ℝ) := W
  -- The three open intervals are disjoint, including when the middle window is a singleton.
  let s : Fin 3 → ℝ := ![-S, -R, R]
  let t : Fin 3 → ℝ := ![-R, R, S]
  let T (i : Fin 3) : ℝ≥0 := Real.toNNReal (t i - s i)
  have hst (i : Fin 3) : s i ≤ t i := by
    fin_cases i <;> simp [s, t, hRS, (neg_nonpos.mpr hr).trans hr]
  have hend (i : Fin 3) : s i + T i = t i := by
    change s i + ((Real.toNNReal (t i - s i) : ℝ≥0) : ℝ) = t i
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hst i))]
    ring
  have hd : Pairwise (fun i j ↦ Disjoint (Ioo (s i) (s i + T i)) (Ioo (s j) (s j + T j))) := by
    simp only [hend]
    have hsep {a b c d : ℝ} (h : b ≤ c) : Disjoint (Ioo a b) (Ioo c d) :=
      Set.disjoint_left.mpr fun x hx hy ↦ (not_lt_of_ge (hx.2.le.trans h) : ¬ c < x) hy.1
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim
            | exact hsep (show t _ ≤ s _ from le_rfl)
            | exact (hsep (show t _ ≤ s _ from le_rfl)).symm
            | exact hsep ((neg_nonpos.mpr hr).trans hr)
            | exact (hsep ((neg_nonpos.mpr hr).trans hr)).symm
  let X : Fin 3 → C(ℝ, ℝ) → ℂ :=
    ![stabilize_added_factor (-R) (-S) p.1, fun B => singleClippedIntegrand τ hτ f R R p (K, B),
      stabilize_added_factor R S p.2.1]
  let g (i : Fin 3) : C(Icc (0 : ℝ) (T i : ℝ), ℝ) → ℂ := by
    refine Fin.cases (motive := fun j ↦ C(Icc (0 : ℝ) (T j : ℝ), ℝ) → ℂ) ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j))) i
    · exact fun b ↦ Complex.exp (p.1 * -(b (stabilize_window_coord (-S) (-R) (-R)
        ⟨neg_le_neg hRS, le_rfl⟩)) - (S - R : ℝ) * p.1 ^ 2)
    · exact fun b => singleClippedIntegrand τ hτ f R R p (K, stabilize_middle_path hr b)
    · exact fun b ↦ Complex.exp (p.2.1 * b (stabilize_window_coord R S S
        ⟨hRS, le_rfl⟩) - (S - R : ℝ) * p.2.1 ^ 2)
  have hgm (i : Fin 3) : Measurable (g i) := by
    fin_cases i
    · dsimp [g]
      have h := Complex.continuous_ofReal.measurable.comp (ContinuousMap.measurable_eval
        (stabilize_window_coord (-S) (-R) (-R) ⟨neg_le_neg hRS, le_rfl⟩))
      exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul h.neg).sub measurable_const)
    · exact (measurable_singleClippedIntegrand τ hτ f R R p).comp
        (measurable_const.prodMk (continuous_stabilize_middle_path hr).measurable)
    · dsimp [g]
      have h := Complex.continuous_ofReal.measurable.comp
        (ContinuousMap.measurable_eval (stabilize_window_coord R S S ⟨hRS, le_rfl⟩))
      exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul h).sub measurable_const)
  have hX (i : Fin 3) : (g i ∘ Brownian.window (s i) (T i)) =ᵐ[μ] X i := by
    filter_upwards [hW.1] with B hB
    fin_cases i
    · change Complex.exp (p.1 * -(Brownian.window (-S) (Real.toNNReal (-R - -S)) B
          (stabilize_window_coord (-S) (-R) (-R) ⟨neg_le_neg hRS, le_rfl⟩)) -
          (S - R : ℝ) * p.1 ^ 2) = stabilize_added_factor (-R) (-S) p.1 B
      rw [stabilize_window_eval (-S) (-R) (-R) _ B, stabilize_added_factor,
        abs_of_nonpos (by linarith : -S - -R ≤ 0), show -(-S - -R) = S - R by ring]
      push_cast
      rw [neg_sub]
    · exact stabilize_clipped_middle τ hτ f p K hr hR B hB
    · change Complex.exp (p.2.1 * Brownian.window R (Real.toNNReal (S - R)) B
          (stabilize_window_coord R S S ⟨hRS, le_rfl⟩) - (S - R : ℝ) * p.2.1 ^ 2) =
          stabilize_added_factor R S p.2.1 B
      rw [stabilize_window_eval R S S _ B, stabilize_added_factor, abs_of_nonneg (sub_nonneg.mpr hRS)]
      push_cast
      rfl
  have hind : iIndepFun X μ :=
    ((Brownian.iIndepFun_windows hW 3 s T hd).comp g hgm).congr hX
  have hm (i : Fin 3) : AEMeasurable (X i) μ :=
    ((hgm i).comp (Brownian.measurable_window _ _)).aemeasurable.congr (hX i)
  have hleft : (∫ B, X 0 B ∂μ) = 1 := stabilize_endpoint_mean hW (-R) (-S) p.1
  have hright : (∫ B, X 2 B ∂μ) = 1 := stabilize_endpoint_mean hW R S p.2.1
  have hmul := IndepFun.integral_mul_eq_mul_integral
    (hind.indepFun_mul_right₀ hm 1 0 2 (by decide) (by decide))
    (hm 1).aestronglyMeasurable ((hm 0).mul (hm 2)).aestronglyMeasurable
  have hext := IndepFun.integral_mul_eq_mul_integral
    (hind.indepFun (show (0 : Fin 3) ≠ 2 by decide))
    (hm 0).aestronglyMeasurable (hm 2).aestronglyMeasurable
  rw [hleft, hright, mul_one] at hext
  calc
    (∫ B, singleClippedIntegrand τ hτ f R R p (K, B) ∂μ) =
        ∫ B, X 1 B * (X 0 B * X 2 B) ∂μ := by
      change (∫ B, X 1 B ∂μ) = ∫ B, (X 1 * (X 0 * X 2)) B ∂μ
      rw [hmul, hext, mul_one]
    _ = ∫ B, singleClippedIntegrand τ hτ f R S p (K, B) ∂μ := by
      apply integral_congr_ae
      filter_upwards with B
      change singleClippedIntegrand τ hτ f R R p (K, B) *
        (stabilize_added_factor (-R) (-S) p.1 B * stabilize_added_factor R S p.2.1 B) = _
      simp only [singleClippedIntegrand, stabilize_added_factor, ← Complex.exp_add,
        singleEndpointExponent, abs_of_nonpos (show -S - -R ≤ 0 by linarith),
        abs_of_nonneg (sub_nonneg.mpr hRS)]
      congr 1
      push_cast
      ring

/-- Extending the endpoints preserves the generating integral for a fixed cut and clip. -/
theorem single_clipped_integral_eq (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    {R S : ℝ} (hr : 0 ≤ R) (hR : wedgeRadius f ≤ R) (hRS : R ≤ S) (p : SingleParameters)
    (hleft : Integrable (singleClippedIntegrand t ht f R R p) (singleProductLaw μ W))
    (hright : Integrable (singleClippedIntegrand t ht f R S p) (singleProductLaw μ W)) :
    (∫ w, singleClippedIntegrand t ht f R R p w ∂singleProductLaw μ W) =
      ∫ w, singleClippedIntegrand t ht f R S p w ∂singleProductLaw μ W := by
  rw [singleProductLaw, integral_prod _ hleft, integral_prod _ hright]
  exact integral_congr_ae (Eventually.of_forall
    (stabilize_conditional_compare ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) t ht f hr hR hRS p))

/-- A Brownian site has variance twice its distance from the origin. -/
theorem single_stabilize_brownian_exp (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (x a : ℝ) :
    Integrable (fun B : C(ℝ, ℝ) => Real.exp (a * |B x|)) (W : Measure C(ℝ, ℝ)) ∧
    (∫ B : C(ℝ, ℝ), Real.exp (a * |B x|) ∂(W : Measure C(ℝ, ℝ))) ≤
      2 * Real.exp (a ^ 2 * |x|) := by
  have hw := (isTwoSidedWienerVar2_iff_kp2 W).mp hW
  have hh : (fun B : C(ℝ, ℝ) => B x) =ᵐ[(W : Measure C(ℝ, ℝ))]
      (fun B => B x - B 0) := by
    filter_upwards [hw.1] with B hB
    simp only [hB, sub_zero]
  have h := (Brownian.hasLaw_increment hw 0 x).congr hh
  have hcast : ((2 * Real.toNNReal |x - 0| : ℝ≥0) : ℝ) = 2 * |x| := by
    push_cast
    rw [sub_zero, Real.coe_toNNReal _ (abs_nonneg _)]
  have he (c : ℝ) :
      (∫ B : C(ℝ, ℝ), Real.exp (c * B x) ∂(W : Measure C(ℝ, ℝ))) =
        Real.exp (c ^ 2 * |x|) := by
    change mgf (fun B : C(ℝ, ℝ) => B x) _ c = _
    rw [mgf_gaussianReal h c, hcast, zero_mul, zero_mul, zero_add]
    congr 1
    ring
  let G (B : C(ℝ, ℝ)) := Real.exp (a * |B x|)
  let H (B : C(ℝ, ℝ)) := Real.exp (a * B x) + Real.exp (-a * B x)
  have hg : Measurable G := ((continuous_eval_const x).abs.const_mul a).measurable.exp
  have h1 := h.integrable_fun_comp (integrable_exp_mul_gaussianReal a)
  have h2 := h.integrable_fun_comp (integrable_exp_mul_gaussianReal (-a))
  have hi : Integrable H (W : Measure C(ℝ, ℝ)) := h1.add h2
  have hle (B : C(ℝ, ℝ)) : G B ≤ H B := by
    rcases le_total 0 (B x) with hB | hB
    · simp only [G, H, abs_of_nonneg hB]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · simp only [G, H, abs_of_nonpos hB, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hGi : Integrable G (W : Measure C(ℝ, ℝ)) := hi.mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun B => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle B)
  refine ⟨hGi, (integral_mono hGi hi hle).trans_eq ?_⟩
  change (∫ B, (fun B : C(ℝ, ℝ) => Real.exp (a * B x)) B +
    (fun B : C(ℝ, ℝ) => Real.exp (-a * B x)) B ∂(W : Measure C(ℝ, ℝ))) = _
  rw [integral_add h1 h2, he, he, neg_sq, two_mul]

theorem measurable_single_stabilize_maximum (f : FiniteWedge) :
    Measurable (centeredWedgeMaximum f) :=
  (Continuous.finset_sup'_apply (Finset.attach_nonempty_iff.mpr f.nonempty)
    (f := fun (x : f.sites) (B : C(ℝ, ℝ)) => f.height x - B x)
    (fun x _ => continuous_const.sub (continuous_eval_const (x : ℝ)))).measurable

theorem single_stabilize_maximum_exp (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) :
    Integrable (fun B => Real.exp (8 * |centeredWedgeMaximum f B|)) (W : Measure C(ℝ, ℝ)) := by
  classical
  let g (x : f.sites) (B : C(ℝ, ℝ)) := Real.exp (8 * |f.height x|) * Real.exp (8 * |B x|)
  have hi : Integrable (fun B => ∑ x ∈ f.sites.attach, g x B) (W : Measure C(ℝ, ℝ)) :=
    integrable_finsetSum _ fun x _ =>
      ((single_stabilize_brownian_exp W hW x 8).1.const_mul _)
  have hmeas := (continuous_abs.measurable.comp (measurable_single_stabilize_maximum f)).const_mul 8
  apply hi.mono' hmeas.exp.aestronglyMeasurable
  filter_upwards with B
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr f.nonempty)
    (fun x : f.sites => f.height x - B x)
  change centeredWedgeMaximum f B = _ at he
  change ‖Real.exp (8 * |centeredWedgeMaximum f B|)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, he]
  calc
    _ ≤ g x B := by
      dsimp only [g]
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num))
    _ ≤ _ := Finset.single_le_sum (f := fun x => g x B) (fun _ _ => by positivity) hx

theorem single_stabilize_clipped_max_le (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (R : ℝ)
    (w : BrownianField) :
    |singleClippedMaximum t ht f R w| ≤ |centeredWedgeMaximum f w.2| + 2 * R ^ 2 := by
  classical
  let b (x : f.sites) := f.height x - w.2 x
  let v (x : f.sites) := f.height x - (w.2 x - singleClippedHeight t ht R x w +
    singleClippedHeight t ht R 0 w)
  let m := centeredWedgeMaximum f w.2
  let n := singleClippedMaximum t ht f R w
  have h (x : f.sites) : |v x - b x| ≤ 2 * R ^ 2 := by
    rw [show v x - b x = singleClippedHeight t ht R x w - singleClippedHeight t ht R 0 w by
      dsimp only [v, b]; ring]
    exact (abs_sub _ _).trans (by
      linarith only [abs_singleClippedHeight_le t ht R x w, abs_singleClippedHeight_le t ht R 0 w])
  have hmv : n ≤ m + 2 * R ^ 2 := by
    apply Finset.sup'_le
    intro x hx
    have hbm : b x ≤ m := Finset.le_sup' b hx
    linarith only [(abs_le.mp (h x)).2, hbm]
  have hvm : m ≤ n + 2 * R ^ 2 := by
    apply Finset.sup'_le
    intro x hx
    have hvn : v x ≤ n := Finset.le_sup' v hx
    linarith only [(abs_le.mp (h x)).1, hvn]
  have hn : |n - m| ≤ 2 * R ^ 2 := abs_le.mpr ⟨by linarith only [hvm], by linarith only [hmv]⟩
  calc
    |n| = |(n - m) + m| := by rw [sub_add_cancel]
    _ ≤ |n - m| + |m| := abs_add_le _ _
    _ ≤ _ := by linarith only [hn]

/-- Bad readouts among the finitely many starts, with zero included. -/
def singleStabilizeBad (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (R : ℝ) : Set BrownianField :=
  ⋃ x ∈ insert 0 f.sites, {w | singleClippedHeight t ht R x w ≠ (heightChange t ht univ 0 x w).toReal}

theorem measurableSet_singleStabilizeBad (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (R : ℝ) :
    MeasurableSet (singleStabilizeBad t ht f R) :=
  MeasurableSet.biUnion (insert 0 f.sites).finite_toSet.countable fun x _ =>
    (measurableSet_eq_fun (measurable_singleClippedHeight t ht R x)
      (measurable_heightChange t ht univ 0 x).ereal_toReal).compl

theorem single_stabilize_bad_mass (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) : ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ ∀ R ≥ r,
      2 * wedgeRadius f ≤ R →
      (singleProductLaw μ W).real (singleStabilizeBad t ht f R) ≤ C * Real.exp (-c * R ^ 2) := by
  classical
  obtain ⟨r, c, C, hr, hc, hC, htail⟩ := single_stabilize_clipped_height_tail μ hμ W hW t ht
  let I := insert (0 : ℝ) f.sites
  refine ⟨r, c, (I.card : ℝ) * C, hr, hc, mul_pos (by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩) hC, ?_⟩
  intro R hR hf
  let ν := singleProductLaw μ W
  let E (x : ℝ) := {w | singleClippedHeight t ht R x w ≠ (heightChange t ht univ 0 x w).toReal}
  have hm (x : ℝ) (hx : x ∈ I) : ν.real (E x) ≤ C * Real.exp (-c * R ^ 2) := by
    have hxR : |x| ≤ R / 2 := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [abs_zero]
        exact div_nonneg (le_trans hr.le hR) (by norm_num)
      · linarith only [single_stabilize_site_bound f ⟨x, hx⟩, hf]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (htail R hR x hxR))
  let : IsProbabilityMeasure ν := by unfold ν singleProductLaw; infer_instance
  calc
    _ ≤ ∑ x ∈ I, ν.real (E x) := measureReal_biUnion_finset_le I E
    _ ≤ ∑ _x ∈ I, C * Real.exp (-c * R ^ 2) := Finset.sum_le_sum hm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end FPPFluctuations.Landscape.Single

end
