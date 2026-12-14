module

public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Window.Independence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases

/-! Absolute integrability and radius invariance of the reference at ls:306–310. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem reference_radius_nonneg (f : FiniteWedge) : 0 ≤ wedgeRadius f := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem reference_site_bound (f : FiniteWedge) (x : f.sites) :
    |(x : ℝ)| ≤ wedgeRadius f := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs x.property))

private theorem reference_measurable_max (f : FiniteWedge) :
    Measurable (centeredWedgeMaximum f) := by
  unfold centeredWedgeMaximum
  exact (Continuous.finset_sup'_apply (Finset.attach_nonempty_iff.mpr f.nonempty)
    (f := fun (x : f.sites) (B : C(ℝ, ℝ)) ↦ f.height x - B x)
    (fun x _ ↦ continuous_const.sub (continuous_eval_const (x : ℝ)))).measurable

private theorem reference_eval_exp {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (x c : ℝ) :
    Integrable (fun B : C(ℝ, ℝ) ↦ Real.exp (c * B x)) (W : Measure C(ℝ, ℝ)) := by
  have h := Brownian.hasLaw_increment hW 0 x
  have he : (fun B : C(ℝ, ℝ) ↦ B x) =ᵐ[(W : Measure C(ℝ, ℝ))]
      (fun B ↦ B x - B 0) := by
    filter_upwards [hW.1] with B hB
    simp [hB]
  exact (h.congr he).integrable_fun_comp (integrable_exp_mul_gaussianReal c)

private theorem reference_max_exp {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (f : FiniteWedge) (c : ℝ) :
    Integrable (fun B ↦ Real.exp (c * centeredWedgeMaximum f B)) (W : Measure C(ℝ, ℝ)) := by
  classical
  let g (x : f.sites) (B : C(ℝ, ℝ)) := Real.exp (c * (f.height x - B x))
  have hg (x : f.sites) : Integrable (g x) (W : Measure C(ℝ, ℝ)) := by
    have he (B : C(ℝ, ℝ)) : c * (f.height x - B x) = c * f.height x + (-c) * B x := by ring
    simp only [g, he, Real.exp_add]
    exact (reference_eval_exp hW x (-c)).const_mul _
  have hs : Integrable (fun B ↦ ∑ x ∈ f.sites.attach, g x B) (W : Measure C(ℝ, ℝ)) :=
    integrable_finsetSum _ (fun x _ ↦ hg x)
  apply hs.mono' ((measurable_const.mul (reference_measurable_max f)).exp.aestronglyMeasurable)
  filter_upwards with B
  -- The maximizing site may depend on the path. Sum over all sites to dominate its value.
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr f.nonempty)
    (fun x : f.sites ↦ f.height x - B x)
  change centeredWedgeMaximum f B = f.height x - B x at he
  change ‖Real.exp (c * centeredWedgeMaximum f B)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, he]
  exact Finset.single_le_sum (f := fun x ↦ g x B) (fun i _ ↦ (Real.exp_pos _).le) hx

private theorem reference_exp_memLp_three {μ : Measure C(ℝ, ℝ)} {u : C(ℝ, ℝ) → ℝ}
    (hu : Measurable u) (hi : Integrable (fun B ↦ Real.exp (3 * u B)) μ) :
    MemLp (fun B ↦ Real.exp (u B)) 3 μ := by
  apply (integrable_norm_rpow_iff hu.exp.aestronglyMeasurable (by norm_num) (by simp)).mp
  simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul, mul_comm (3 : ℝ)] using hi

private theorem reference_integrable {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (f : FiniteWedge)
    (R : ℝ) (p : SingleParameters) :
    Integrable (singleReferenceIntegrand f R p) (W : Measure C(ℝ, ℝ)) := by
  let μ : Measure C(ℝ, ℝ) := W
  let a (B : C(ℝ, ℝ)) := p.1.re * B (-R)
  let b (B : C(ℝ, ℝ)) := p.2.1.re * B R
  let c (B : C(ℝ, ℝ)) := p.2.2.re * centeredWedgeMaximum f B
  let K := Real.exp (-(R * (p.1 ^ 2 + p.2.1 ^ 2) : ℂ).re)
  have hl := ContinuousMap.measurable_eval (Y := ℝ) (-R)
  have hr := ContinuousMap.measurable_eval (Y := ℝ) R
  have hm := reference_measurable_max f
  have ha : MemLp (fun B ↦ Real.exp (a B)) 3 μ := reference_exp_memLp_three
    (measurable_const.mul hl) (by simpa only [a, ← mul_assoc] using
      (reference_eval_exp hW (-R) (3 * p.1.re)))
  have hb : MemLp (fun B ↦ Real.exp (b B)) 3 μ := reference_exp_memLp_three
    (measurable_const.mul hr) (by simpa only [b, ← mul_assoc] using
      (reference_eval_exp hW R (3 * p.2.1.re)))
  have hc : MemLp (fun B ↦ Real.exp (c B)) 3 μ := reference_exp_memLp_three
    (measurable_const.mul hm) (by simpa only [c, ← mul_assoc] using
      (reference_max_exp hW f (3 * p.2.2.re)))
  -- Hölder first combines the endpoint factors, then the maximum factor.
  let q : ℝ≥0∞ := ((3 : ℝ≥0∞)⁻¹ + 3⁻¹)⁻¹
  have hab : MemLp (fun B ↦ Real.exp (a B) * Real.exp (b B)) q μ :=
    ha.fun_mul hb (hpqr := ENNReal.HolderTriple.of _ _)
  have hinv : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (3⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have : ENNReal.HolderTriple q 3 1 := ⟨by
    simp only [q, inv_inv, inv_one]
    rw [hinv, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hint : Integrable (fun B ↦ Real.exp (a B) * Real.exp (b B) * Real.exp (c B)) μ :=
    hab.integrable_mul hc
  apply (hint.const_mul K).mono'
  · unfold singleReferenceIntegrand singleEndpointExponent
    exact (Complex.continuous_exp.measurable.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards with B
    have hre (z : ℂ) (x : ℝ) : (z * x).re = z.re * x := by simp [Complex.mul_re]
    simp only [singleReferenceIntegrand, singleEndpointExponent, Complex.ofReal_zero,
      mul_zero, add_zero, Complex.norm_exp, Complex.add_re, Complex.sub_re, hre, K, a, b, c,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr (le_of_eq ?_)
    ring

private theorem reference_endpoint_mean {W : Brownian.PathLaw}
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

private def reference_window_coord (s t x : ℝ) (hx : s ≤ x ∧ x ≤ t) :
    Icc (0 : ℝ) (Real.toNNReal (t - s) : ℝ) :=
  ⟨x - s, sub_nonneg.mpr hx.1,
    (sub_le_sub_right hx.2 s).trans (Real.le_coe_toNNReal _)⟩

private theorem reference_window_eval (s t x : ℝ) (hx : s ≤ x ∧ x ≤ t) (B : C(ℝ, ℝ)) :
    Brownian.window s (Real.toNNReal (t - s)) B (reference_window_coord s t x hx) =
      B x - B s := by
  change B (s + (x - s)) - B s = _
  rw [show s + (x - s) = x by ring]

private def reference_middle_eval {R : ℝ} (hR : 0 ≤ R)
    (b : C(Icc (0 : ℝ) (Real.toNNReal (R - -R) : ℝ), ℝ)) (x : ℝ) (hx : -R ≤ x ∧ x ≤ R) : ℝ :=
  b (reference_window_coord (-R) R x hx) -
    b (reference_window_coord (-R) R 0 ⟨neg_nonpos.mpr hR, hR⟩)

private theorem reference_middle_eval_eq {R : ℝ} (hR : 0 ≤ R) (B : C(ℝ, ℝ))
    (hB : B 0 = 0) (x : ℝ) (hx : -R ≤ x ∧ x ≤ R) :
    reference_middle_eval hR (Brownian.window (-R) (Real.toNNReal (R - -R)) B) x hx =
      B x := by
  unfold reference_middle_eval
  rw [reference_window_eval (-R) R x hx,
    reference_window_eval (-R) R 0 ⟨neg_nonpos.mpr hR, hR⟩, hB]
  ring

private noncomputable def reference_middle_factor (f : FiniteWedge) (R : ℝ)
    (hR : wedgeRadius f ≤ R) (p : SingleParameters)
    (b : C(Icc (0 : ℝ) (Real.toNNReal (R - -R) : ℝ), ℝ)) : ℂ :=
  let hr := (reference_radius_nonneg f).trans hR
  let value := reference_middle_eval hr b
  Complex.exp (singleEndpointExponent R
    (value (-R) ⟨le_rfl, (neg_nonpos.mpr hr).trans hr⟩)
    (value R ⟨(neg_nonpos.mpr hr).trans hr, le_rfl⟩) 0
    (f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty)
      (fun x ↦ f.height x - value x (abs_le.mp ((reference_site_bound f x).trans hR)))) p)

private theorem reference_middle_measurable (f : FiniteWedge) (R : ℝ)
    (hR : wedgeRadius f ≤ R) (p : SingleParameters) :
    Measurable (reference_middle_factor f R hR p) := by
  unfold reference_middle_factor singleEndpointExponent
  dsimp only
  have hm (x : ℝ) (hx : -R ≤ x ∧ x ≤ R) :
      Continuous (fun b ↦ reference_middle_eval ((reference_radius_nonneg f).trans hR) b x hx) :=
    (continuous_eval_const _).sub (continuous_eval_const _)
  have hs : Measurable (fun b ↦ f.sites.attach.sup'
      (Finset.attach_nonempty_iff.mpr f.nonempty) (fun x ↦ f.height x -
        reference_middle_eval ((reference_radius_nonneg f).trans hR) b x
          (abs_le.mp ((reference_site_bound f x).trans hR)))) :=
    (Continuous.finset_sup'_apply (Finset.attach_nonempty_iff.mpr f.nonempty)
      (f := fun (x : f.sites) b ↦ f.height x -
        reference_middle_eval ((reference_radius_nonneg f).trans hR) b x
          (abs_le.mp ((reference_site_bound f x).trans hR)))
      (fun x _ ↦ continuous_const.sub (hm x _))).measurable
  have he (x : ℝ) (hx : -R ≤ x ∧ x ≤ R) := (hm x hx).measurable
  exact Complex.continuous_exp.measurable.comp (by fun_prop)

private noncomputable def reference_added_factor (s t : ℝ) (z : ℂ) (B : C(ℝ, ℝ)) : ℂ :=
  Complex.exp (z * (B t - B s) - (|t - s| : ℝ) * z ^ 2)

private theorem reference_ordered_radius {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (f : FiniteWedge)
    {R S : ℝ} (hR : wedgeRadius f ≤ R) (hRS : R ≤ S) (p : SingleParameters) :
    (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ))) =
      ∫ B, singleReferenceIntegrand f S p B ∂(W : Measure C(ℝ, ℝ)) := by
  let μ : Measure C(ℝ, ℝ) := W
  have hr : 0 ≤ R := (reference_radius_nonneg f).trans hR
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
    ![reference_added_factor (-R) (-S) p.1, singleReferenceIntegrand f R p,
      reference_added_factor R S p.2.1]
  let g (i : Fin 3) : C(Icc (0 : ℝ) (T i : ℝ), ℝ) → ℂ := by
    refine Fin.cases (motive := fun j ↦ C(Icc (0 : ℝ) (T j : ℝ), ℝ) → ℂ) ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j))) i
    · exact fun b ↦ Complex.exp (p.1 * -(b (reference_window_coord (-S) (-R) (-R)
        ⟨neg_le_neg hRS, le_rfl⟩)) - (S - R : ℝ) * p.1 ^ 2)
    · exact reference_middle_factor f R hR p
    · exact fun b ↦ Complex.exp (p.2.1 * b (reference_window_coord R S S
        ⟨hRS, le_rfl⟩) - (S - R : ℝ) * p.2.1 ^ 2)
  have hgm (i : Fin 3) : Measurable (g i) := by
    fin_cases i
    · dsimp [g]
      have h := Complex.continuous_ofReal.measurable.comp (ContinuousMap.measurable_eval
        (reference_window_coord (-S) (-R) (-R) ⟨neg_le_neg hRS, le_rfl⟩))
      exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul h.neg).sub measurable_const)
    · exact reference_middle_measurable f R hR p
    · dsimp [g]
      have h := Complex.continuous_ofReal.measurable.comp
        (ContinuousMap.measurable_eval (reference_window_coord R S S ⟨hRS, le_rfl⟩))
      exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul h).sub measurable_const)
  have hX (i : Fin 3) : (g i ∘ Brownian.window (s i) (T i)) =ᵐ[μ] X i := by
    filter_upwards [hW.1] with B hB
    fin_cases i
    · change Complex.exp (p.1 * -(Brownian.window (-S) (Real.toNNReal (-R - -S)) B
          (reference_window_coord (-S) (-R) (-R) ⟨neg_le_neg hRS, le_rfl⟩)) -
          (S - R : ℝ) * p.1 ^ 2) = reference_added_factor (-R) (-S) p.1 B
      rw [reference_window_eval (-S) (-R) (-R) _ B, reference_added_factor,
        abs_of_nonpos (by linarith : -S - -R ≤ 0), show -(-S - -R) = S - R by ring]
      push_cast
      rw [neg_sub]
    · change reference_middle_factor f R hR p (Brownian.window (-R)
          (Real.toNNReal (R - -R)) B) = singleReferenceIntegrand f R p B
      simp only [reference_middle_factor, reference_middle_eval_eq _ _ hB,
        singleReferenceIntegrand, centeredWedgeMaximum]
    · change Complex.exp (p.2.1 * Brownian.window R (Real.toNNReal (S - R)) B
          (reference_window_coord R S S ⟨hRS, le_rfl⟩) - (S - R : ℝ) * p.2.1 ^ 2) =
          reference_added_factor R S p.2.1 B
      rw [reference_window_eval R S S _ B, reference_added_factor, abs_of_nonneg (sub_nonneg.mpr hRS)]
      push_cast
      rfl
  have hind : iIndepFun X μ :=
    ((Brownian.iIndepFun_windows hW 3 s T hd).comp g hgm).congr hX
  have hm (i : Fin 3) : AEMeasurable (X i) μ :=
    ((hgm i).comp (Brownian.measurable_window _ _)).aemeasurable.congr (hX i)
  have hleft : (∫ B, X 0 B ∂μ) = 1 := reference_endpoint_mean hW (-R) (-S) p.1
  have hright : (∫ B, X 2 B ∂μ) = 1 := reference_endpoint_mean hW R S p.2.1
  have hmul := IndepFun.integral_mul_eq_mul_integral
    (hind.indepFun_mul_right₀ hm 1 0 2 (by decide) (by decide))
    (hm 1).aestronglyMeasurable ((hm 0).mul (hm 2)).aestronglyMeasurable
  have hext := IndepFun.integral_mul_eq_mul_integral
    (hind.indepFun (show (0 : Fin 3) ≠ 2 by decide))
    (hm 0).aestronglyMeasurable (hm 2).aestronglyMeasurable
  rw [hleft, hright, mul_one] at hext
  calc
    (∫ B, singleReferenceIntegrand f R p B ∂μ) = ∫ B, X 1 B * (X 0 B * X 2 B) ∂μ := by
      change (∫ B, X 1 B ∂μ) = ∫ B, (X 1 * (X 0 * X 2)) B ∂μ
      rw [hmul, hext, mul_one]
    _ = ∫ B, singleReferenceIntegrand f S p B ∂μ := by
      apply integral_congr_ae
      filter_upwards with B
      change singleReferenceIntegrand f R p B *
        (reference_added_factor (-R) (-S) p.1 B * reference_added_factor R S p.2.1 B) = _
      simp only [singleReferenceIntegrand, reference_added_factor, ← Complex.exp_add,
        singleEndpointExponent, abs_of_nonpos (show -S - -R ≤ 0 by linarith),
        abs_of_nonneg (sub_nonneg.mpr hRS)]
      congr 1
      push_cast
      ring

/-- Extending the Brownian window containing the wedge support preserves the reference mean. -/
theorem single_reference_independent_radius (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (R S : ℝ)
    (hR : wedgeRadius f ≤ R) (hS : wedgeRadius f ≤ S) (p : SingleParameters) :
    Integrable (singleReferenceIntegrand f R p) (W : Measure C(ℝ, ℝ)) ∧
      (∫ B, singleReferenceIntegrand f R p B ∂(W : Measure C(ℝ, ℝ))) =
        ∫ B, singleReferenceIntegrand f S p B ∂(W : Measure C(ℝ, ℝ)) := by
  have h := (isTwoSidedWienerVar2_iff_kp2 W).mp hW
  refine ⟨reference_integrable h f R p, ?_⟩
  rcases le_total R S with hrs | hsr
  · exact reference_ordered_radius h f hR hrs p
  · exact (reference_ordered_radius h f hS hsr p).symm

end FPPFluctuations.Landscape.Single

end
