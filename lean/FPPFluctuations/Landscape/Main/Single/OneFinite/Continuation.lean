module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
import FPPFluctuations.Landscape.Main.Single.Analytic.Limit
import FPPFluctuations.Landscape.Main.Single.HalfPlanes.Holomorphic
import FPPFluctuations.Landscape.Main.Single.Reference.Radius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Continuation of the unlogged finite-wedge expectation on the two right half-planes
(landscape.tex, lines 380–382). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private noncomputable def oneFiniteLinear (x y : ℝ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  (x : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (y : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem oneFiniteLinear_apply (x y : ℝ) (p : ℂ × ℂ) :
    oneFiniteLinear x y p = (x : ℂ) * p.1 + (y : ℂ) * p.2 := by
  simp [oneFiniteLinear, smul_eq_mul]

private theorem norm_oneFiniteLinear_le (x y : ℝ) : ‖oneFiniteLinear x y‖ ≤ |x| + |y| := by
  unfold oneFiniteLinear
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..))

private theorem analytic_single_reference_diagonal (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun z => ∫ B, singleDiagonalIntegrand (wedgeRadius f)
      (B (-wedgeRadius f)) (B (wedgeRadius f)) (centeredWedgeMaximum f B) z
      ∂(W : Measure C(ℝ, ℝ))) p := by
  classical
  let R := wedgeRadius f
  let x (B : C(ℝ, ℝ)) := B (-R) + centeredWedgeMaximum f B
  let y (B : C(ℝ, ℝ)) := B R + centeredWedgeMaximum f B
  let X (B : C(ℝ, ℝ)) := oneFiniteLinear (x B) (y B)
  let Q (z : ℂ × ℂ) := (R : ℂ) * (z.1 ^ 2 + z.2 ^ 2)
  have he (z : ℂ × ℂ) (B : C(ℝ, ℝ)) :
      singleReferenceIntegrand f R (z.1, z.2, z.1 + z.2) B = Complex.exp (X B z - Q z) := by
    simp only [singleReferenceIntegrand, singleEndpointExponent, Complex.ofReal_zero,
      mul_zero, add_zero, X, Q, oneFiniteLinear_apply, x, y, Complex.ofReal_add]
    congr 1
    ring
  have hm : Measurable (centeredWedgeMaximum f) := by
    unfold centeredWedgeMaximum
    exact (Continuous.finset_sup'_apply (Finset.attach_nonempty_iff.mpr f.nonempty)
      (f := fun (z : f.sites) (B : C(ℝ, ℝ)) => f.height z - B z)
      (fun z _ => continuous_const.sub (continuous_eval_const (z : ℝ)))).measurable
  have hX : AEStronglyMeasurable X (W : Measure C(ℝ, ℝ)) := by
    have hx : Measurable x := (ContinuousMap.measurable_eval _).add hm
    have hy : Measurable y := (ContinuousMap.measurable_eval _).add hm
    unfold X oneFiniteLinear
    exact (((Complex.continuous_ofReal.measurable.comp hx).smul_const _).add
      ((Complex.continuous_ofReal.measurable.comp hy).smul_const _)).aestronglyMeasurable
  let ρ : ℝ≥0 := ‖p‖₊ + 1
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let s (i : Bool) : ℝ := if i then ρ else -(ρ : ℝ)
  let z (i : Bool × Bool) : ℂ × ℂ := (s i.1, s i.2)
  have hI (i : Bool × Bool) : Integrable (fun B => Complex.exp (X B (z i)))
      (W : Measure C(ℝ, ℝ)) := by
    have hi := (single_reference_independent_radius W hW f R R le_rfl le_rfl
      ((z i).1, (z i).2, (z i).1 + (z i).2)).1
    apply (hi.const_mul (Complex.exp (Q (z i)))).congr
    filter_upwards with B
    rw [he, ← Complex.exp_add]
    congr 1
    ring
  have hExp : Integrable (fun B => Real.exp ((ρ : ℝ) * ‖X B‖)) (W : Measure C(ℝ, ℝ)) := by
    apply (integrable_finsetSum (Finset.univ : Finset (Bool × Bool))
      (fun i _ => (hI i).norm)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX.norm.const_mul (ρ : ℝ)))
    filter_upwards with B
    let i : Bool × Bool := (decide (0 ≤ x B), decide (0 ≤ y B))
    have hsign (v : ℝ) : s (decide (0 ≤ v)) * v = (ρ : ℝ) * |v| := by
      by_cases hv : 0 ≤ v
      · simp [s, hv, abs_of_nonneg hv]
      · simp [s, hv, abs_of_neg (lt_of_not_ge hv)]
    have hi : (X B (z i)).re = (ρ : ℝ) * (|x B| + |y B|) := by
      simp only [X, oneFiniteLinear_apply, z, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, i, mul_add]
      rw [mul_comm (x B), mul_comm (y B), hsign, hsign]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ ‖Complex.exp (X B (z i))‖ := by
        rw [Complex.norm_exp, hi]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (norm_oneFiniteLinear_le _ _) ρ.property)
      _ ≤ _ := Finset.single_le_sum (f := fun j => ‖Complex.exp (X B (z j))‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ _)
  have hp : p ∈ Metric.eball (0 : ℂ × ℂ) ρ := by
    simpa only [Metric.mem_eball, edist_zero_right, enorm_lt_coe, ρ] using
      (lt_add_of_pos_right ‖p‖₊ (by norm_num : (0 : ℝ≥0) < 1))
  have hM := single_analyticOnNhd_integral_exp_linear hρ hX hExp p hp
  have hQ : AnalyticAt ℂ Q p :=
    analyticAt_const.mul ((((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).pow 2).add
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).pow 2))
  refine (hQ.neg.cexp.mul hM).congr (Eventually.of_forall fun z => ?_)
  change Complex.exp (-Q z) * (∫ B, Complex.exp (X B z) ∂(W : Measure C(ℝ, ℝ))) =
    ∫ B, singleReferenceIntegrand f R (z.1, z.2, z.1 + z.2) B ∂(W : Measure C(ℝ, ℝ))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with B
  change Complex.exp (-Q z) * Complex.exp (X B z) =
    singleReferenceIntegrand f R (z.1, z.2, z.1 + z.2) B
  rw [he, ← Complex.exp_add, sub_eq_neg_add]

private theorem oneFinite_eqOn_halfPlanes {F G : ℂ × ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hF : AnalyticOnNhd ℂ F ({z : ℂ | 0 < z.re} ×ˢ {z : ℂ | 0 < z.re}))
    (hG : AnalyticOnNhd ℂ G ({z : ℂ | 0 < z.re} ×ˢ {z : ℂ | 0 < z.re}))
    (heq : EqOn F G (Metric.ball 0 ε ∩ ({z : ℂ | 0 < z.re} ×ˢ {z : ℂ | 0 < z.re}))) :
    EqOn F G ({z : ℂ | 0 < z.re} ×ˢ {z : ℂ | 0 < z.re}) := by
  let H : Set ℂ := {z | 0 < z.re}
  let c : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hc : c ∈ H := by change 0 < c.re; simp [c, half_pos hε]
  have hcε : (c, c) ∈ Metric.ball (0 : ℂ × ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_self]
    simpa only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)] using
      (half_lt_self hε)
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected H := (convex_halfSpace_re_gt 0).isPreconnected
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.inter (hH.prod hH)) (c, c) ⟨hcε, hc, hc⟩
  let D := Metric.ball c δ
  have hcD : c ∈ D := Metric.mem_ball_self hδ
  have hprod {v w : ℂ} (hv : v ∈ D) (hw : w ∈ D) :
      (v, w) ∈ Metric.ball (0 : ℂ × ℂ) ε ∩ (H ×ˢ H) := by
    apply hsub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hv, hw⟩
  have hDH : D ⊆ H := fun _ hz => (hprod hz hcD).2.1
  have hleft (v w : ℂ) : AnalyticAt ℂ (fun u : ℂ => (u, w)) v :=
    analyticAt_id.prod analyticAt_const
  have hright (v w : ℂ) : AnalyticAt ℂ (fun u : ℂ => (v, u)) w :=
    analyticAt_const.prod analyticAt_id
  have hfirst (w : ℂ) (hw : w ∈ D) : EqOn (fun v => F (v, w)) (fun v => G (v, w)) H := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := fun v => F (v, w)) (g := fun v => G (v, w))
      (fun v hv => (hF (v, w) ⟨hv, hDH hw⟩).comp (f := fun u => (u, w)) (hleft v w))
      (fun v hv => (hG (v, w) ⟨hv, hDH hw⟩).comp (f := fun u => (u, w)) (hleft v w))
      hpre hc ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hcD] with v hv
    exact heq (hprod hv hw)
  rintro ⟨v, w⟩ ⟨hv, hw⟩
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => (hF (v, z) ⟨hv, hz⟩).comp (hright v z))
    (fun z hz => (hG (v, z) ⟨hv, hz⟩).comp (hright v z))
    hpre hc ?_ hw
  filter_upwards [Metric.isOpen_ball.mem_nhds hcD] with z hz
  exact hfirst z hz hv

/-- A cubic identity on a small ball determines the unlogged limit on both right half-planes. -/
theorem tendsto_single_cubic_diagonal_of_small_ball
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    let A := fun (R : ℕ) p => ∫ w, singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
      (singleForwardMaximum t ht f univ w).toReal p ∂singleProductLaw μ W
    let G := fun (p : ℂ × ℂ) => Complex.exp (t * (p.1 ^ 3 + p.2 ^ 3) / 3) *
      ∫ B, singleDiagonalIntegrand (wedgeRadius f) (B (-wedgeRadius f)) (B (wedgeRadius f))
        (centeredWedgeMaximum f B) p ∂(W : Measure C(ℝ, ℝ))
    (∃ ε > (0 : ℝ), TendstoLocallyUniformlyOn A G atTop (Metric.ball 0 ε)) →
      ∀ p : ℂ × ℂ, 0 < p.1.re → 0 < p.2.re → Tendsto (fun R => A R p) atTop (𝓝 (G p)) := by
  intro A G hsmall p hp₁ hp₂
  let H : Set ℂ := {z | 0 < z.re}
  obtain ⟨ε, hε, hsmall⟩ := hsmall
  obtain ⟨F, hF, _, hlim⟩ := exists_single_holomorphic_diagonal_limit μ hμ W hW t ht f
  have hG : AnalyticOnNhd ℂ G (H ×ˢ H) := by
    intro z _
    dsimp only [G]
    refine AnalyticAt.mul ((AnalyticAt.div_const (c := (3 : ℂ)) (analyticAt_const.mul ?_)).cexp)
      (analytic_single_reference_diagonal W hW f z)
    exact (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z).pow 3).add
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z).pow 3)
  have heq : EqOn F G (H ×ˢ H) :=
    oneFinite_eqOn_halfPlanes hε hF hG fun _ hz =>
      tendsto_nhds_unique (hlim.tendsto_at hz.2) (hsmall.tendsto_at hz.1)
  have hp : p ∈ H ×ˢ H := ⟨hp₁, hp₂⟩
  rw [← heq hp]
  exact hlim.tendsto_at hp

end FPPFluctuations.Landscape.Single

end
