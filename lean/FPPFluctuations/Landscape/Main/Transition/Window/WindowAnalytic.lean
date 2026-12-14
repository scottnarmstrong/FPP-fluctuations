module

public import FPPFluctuations.Landscape.Main.Transition.Window.WindowTerminal
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Separate holomorphy and dense-grid approximation on each compact spatial window
(landscape.tex lines 632–640 and 663). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Integrate out the anchor height in the compact-window form of ls:414–415. -/
@[expose] noncomputable def windowTransform (h : C(ℝ, ℝ)) (R : ℝ≥0)
    (lam mu : RightHalfPlane) : ℂ :=
  let a := (lam : ℂ) + (mu : ℂ)
  a⁻¹ * ∫ B : C(ℝ, ℝ),
    Complex.exp ((lam : ℂ) * B (-(R : ℝ)) + (mu : ℂ) * B R -
      (R : ℝ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2) +
      a * sSup (range fun x : Icc (-(R : ℝ)) (R : ℝ) => h x - B x))
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

/-- Holomorphy on the open right half-plane expressed using local extensions. -/
@[expose] def halfPlaneHolomorphic (f : RightHalfPlane → ℂ) : Prop :=
  ∀ z : RightHalfPlane, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (z : ℂ) ∧
    (fun w : RightHalfPlane => g w) =ᶠ[𝓝 z] f

private theorem window_profile_bound (h : C(ℝ, ℝ)) (R : ℝ≥0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), |h x| ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_Icc.image h.continuous.abs).bddAbove
  exact ⟨max c 0, le_max_right _ _, fun x hx => (hc ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private theorem abs_windowBarrierMaximum_le {h : C(ℝ, ℝ)} {R : ℝ≥0} {c : ℝ}
    (hc : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), |h x| ≤ c) (B : C(ℝ, ℝ)) :
    |windowBarrierMaximum h R B| ≤ c + windowPathBound R B := by
  obtain ⟨x, hx⟩ := (isGreatest_windowBarrierMaximum h R B).1
  rw [← hx]
  exact (abs_sub _ _).trans (add_le_add (hc x x.property)
    (abs_eval_le_windowPathBound R B x.property))

private theorem norm_window_exp_linear_le (l m : ℂ) (u v p : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ p) :
    ‖Complex.exp (l * (u : ℂ) + m * (v : ℂ))‖ ≤ Real.exp ((‖l‖ + ‖m‖) * p) := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.add_re]
  have h (z : ℂ) (x : ℝ) (hx : |x| ≤ p) : (z * (x : ℂ)).re ≤ ‖z‖ * p := by
    refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rw [add_mul]
  exact add_le_add (h l u hu) (h m v hv)

private theorem differentiable_window_linear_integral (R : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
    (X Y : C(ℝ, ℝ) → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXb : ∀ B, |X B| ≤ c + 2 * windowPathBound R B)
    (hYb : ∀ B, |Y B| ≤ c + 2 * windowPathBound R B) (m : ℂ) :
    Differentiable ℂ (fun l : ℂ => ∫ B : C(ℝ, ℝ), Complex.exp (l * X B + m * Y B)
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) := by
  intro l
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let p B := c + 2 * windowPathBound R B
  let A := ‖l‖ + ‖m‖ + 1
  let F (z : ℂ) (B : C(ℝ, ℝ)) := Complex.exp (z * X B + m * Y B)
  let D (z : ℂ) (B : C(ℝ, ℝ)) := F z B * (X B : ℂ)
  have hF (z : ℂ) : Measurable (F z) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hX)).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hY)))
  have hp B : 0 ≤ p B := add_nonneg hc (mul_nonneg (by norm_num) (windowPathBound_nonneg R B))
  have hbound (z : ℂ) (hz : z ∈ Metric.ball l 1) (B : C(ℝ, ℝ)) :
      ‖F z B‖ ≤ Real.exp (A * p B) := by
    refine (norm_window_exp_linear_le z m (X B) (Y B) (p B) (hXb B) (hYb B)).trans ?_
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ (hp B)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    dsimp [A]
    linarith only [norm_le_norm_sub_add z l, hz]
  have hE (b : ℝ) : Integrable (fun B => Real.exp (b * p B)) W := by
    have he (B : C(ℝ, ℝ)) : b * p B = b * c + (2 * b) * windowPathBound R B := by
      dsimp [p]
      ring
    simp_rw [he, Real.exp_add]
    exact (integrable_exp_windowPathBound R (2 * b)).const_mul _
  have hFi : Integrable (F l) W := (hE A).mono' (hF l).aestronglyMeasurable
    (Eventually.of_forall (hbound l (Metric.mem_ball_self zero_lt_one)))
  have hD (z : ℂ) (hz : z ∈ Metric.ball l 1) (B : C(ℝ, ℝ)) :
      ‖D z B‖ ≤ Real.exp ((A + 1) * p B) := by
    dsimp only [D]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, one_mul, Real.exp_add]
    refine mul_le_mul (hbound z hz B) ((hXb B).trans ?_) (abs_nonneg _) (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (p B)]
  have hd (B : C(ℝ, ℝ)) (z : ℂ) : HasDerivAt (F · B) (D z B) z := by
    exact (((hasDerivAt_id z).mul_const (X B : ℂ)).add_const (m * Y B)).cexp.congr_deriv
      (by dsimp only [D, F, id_eq]; rw [one_mul])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := W) (F := F) (F' := D) (Metric.ball_mem_nhds l zero_lt_one)
    (Eventually.of_forall fun z => (hF z).aestronglyMeasurable) hFi
    ((hF l).mul (Complex.continuous_ofReal.measurable.comp hX)).aestronglyMeasurable
    (Eventually.of_forall fun B z hz => hD z hz B) (hE (A + 1))
    (Eventually.of_forall fun B z _ => hd B z)).2.differentiableAt

private theorem windowTransform_eq_linear (h : C(ℝ, ℝ)) (R : ℝ≥0)
    (lam mu : RightHalfPlane) :
    windowTransform h R lam mu =
      (((lam : ℂ) + (mu : ℂ))⁻¹ * Complex.exp (-(R : ℝ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2))) *
        ∫ B : C(ℝ, ℝ), Complex.exp
          ((lam : ℂ) * ((B (-(R : ℝ)) + windowBarrierMaximum h R B : ℝ) : ℂ) +
           (mu : ℂ) * ((B R + windowBarrierMaximum h R B : ℝ) : ℂ))
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  rw [mul_assoc, ← integral_const_mul]
  unfold windowTransform
  dsimp only
  congr 1
  apply integral_congr_ae
  filter_upwards with B
  rw [← Complex.exp_add]
  congr 1
  unfold windowBarrierMaximum
  push_cast
  ring

private theorem halfPlaneHolomorphic_window_linear (R : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
    (X Y : C(ℝ, ℝ) → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXb : ∀ B, |X B| ≤ c + 2 * windowPathBound R B)
    (hYb : ∀ B, |Y B| ≤ c + 2 * windowPathBound R B) (m : RightHalfPlane) :
    halfPlaneHolomorphic (fun l =>
      (((l : ℂ) + (m : ℂ))⁻¹ * Complex.exp (-(R : ℝ) * ((l : ℂ) ^ 2 + (m : ℂ) ^ 2))) *
        ∫ B : C(ℝ, ℝ), Complex.exp ((l : ℂ) * X B + (m : ℂ) * Y B)
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) := by
  intro l
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdZ : DifferentiableOn ℂ (fun z : ℂ => (z + (m : ℂ))⁻¹) U := by
    intro z hz
    have hn : z + (m : ℂ) ≠ 0 := by
      intro he
      have hp := add_pos (show 0 < z.re from hz) m.property
      rw [← Complex.add_re, he, Complex.zero_re] at hp
      exact lt_irrefl _ hp
    have hd : DifferentiableAt ℂ (fun z : ℂ => z + (m : ℂ)) z := by fun_prop
    exact (hd.inv hn).differentiableWithinAt
  have hdE : Differentiable ℂ
      (fun z : ℂ => Complex.exp (-(R : ℝ) * (z ^ 2 + (m : ℂ) ^ 2))) := by fun_prop
  have hdI := differentiable_window_linear_integral R c hc X Y hX hY hXb hYb m
  exact ⟨_, ((hdZ.mul hdE.differentiableOn).mul hdI.differentiableOn).analyticOnNhd
    hU (l : ℂ) l.property, Eventually.of_forall fun _ => rfl⟩

/-- The compact-window transform is separately holomorphic on the right half-planes. -/
theorem windowTransform_halfPlaneHolomorphic (h : C(ℝ, ℝ)) (R : ℝ≥0)
    (lam mu : RightHalfPlane) :
    halfPlaneHolomorphic (fun z => windowTransform h R z mu) ∧
    halfPlaneHolomorphic (windowTransform h R lam) := by
  obtain ⟨c, hc, hcap⟩ := window_profile_bound h R
  let X (B : C(ℝ, ℝ)) := B (-(R : ℝ)) + windowBarrierMaximum h R B
  let Y (B : C(ℝ, ℝ)) := B R + windowBarrierMaximum h R B
  have hX : Measurable X := (ContinuousMap.measurable_eval _).add (measurable_windowBarrierMaximum h R)
  have hY : Measurable Y := (ContinuousMap.measurable_eval _).add (measurable_windowBarrierMaximum h R)
  have hR : -(R : ℝ) ≤ R := by linarith [R.coe_nonneg]
  have hb (x : ℝ) (hx : x ∈ Icc (-(R : ℝ)) (R : ℝ)) (B : C(ℝ, ℝ)) :
      |B x + windowBarrierMaximum h R B| ≤ c + 2 * windowPathBound R B := by
    have h₁ := abs_eval_le_windowPathBound R B hx
    have h₂ := abs_windowBarrierMaximum_le hcap B
    linarith only [h₁, h₂, abs_add_le (B x) (windowBarrierMaximum h R B)]
  have hXb : ∀ B, |X B| ≤ c + 2 * windowPathBound R B := hb _ ⟨le_rfl, hR⟩
  have hYb : ∀ B, |Y B| ≤ c + 2 * windowPathBound R B := hb _ ⟨hR, le_rfl⟩
  constructor
  · simp_rw [windowTransform_eq_linear]
    exact halfPlaneHolomorphic_window_linear R c hc X Y hX hY hXb hYb mu
  · change halfPlaneHolomorphic (fun z => windowTransform h R lam z)
    simp_rw [windowTransform_eq_linear]
    convert halfPlaneHolomorphic_window_linear R c hc Y X hY hX hYb hXb lam using 1
    funext z
    congr 1
    · rw [add_comm (lam : ℂ), add_comm ((lam : ℂ) ^ 2)]
    · apply integral_congr_ae
      exact Eventually.of_forall fun B => congrArg Complex.exp
        (add_comm ((lam : ℂ) * (X B : ℂ)) ((z : ℂ) * (Y B : ℂ)))

private theorem window_radius_le_of_subset (w : FiniteWedge) (R : ℝ≥0)
    (hw : (w.sites : Set ℝ) ⊆ Icc (-(R : ℝ)) (R : ℝ)) : wedgeRadius w ≤ R := by
  classical
  unfold wedgeRadius
  refine Finset.max'_le _ _ _ ?_
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact R.coe_nonneg
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact abs_le.mpr (hw hy)

/-- On a fixed spatial window the wedge transforms converge locally uniformly in both tilts. -/
theorem tendstoLocallyUniformly_windowWedge_windowTransform (h : C(ℝ, ℝ)) (R : ℝ≥0)
    (S : ℕ → Finset ℝ) (hS : ∀ n, (S n).Nonempty) (hm : Monotone S)
    (hd : closure (⋃ n, (S n : Set ℝ)) = Icc (-(R : ℝ)) (R : ℝ)) :
    TendstoLocallyUniformly
      (fun n (z : RightHalfPlane × RightHalfPlane) =>
        wedgeTransform (⟨S n, hS n, fun x => h x⟩ : FiniteWedge) z.1 z.2)
      (fun z => windowTransform h R z.1 z.2) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let p := (atTop : Filter ℕ) ×ˢ 𝓝 z
  let q := windowBarrierMaximum h R
  let qn n := windowGridMaximum h (S n) (hS n)
  let L : ℕ × (RightHalfPlane × RightHalfPlane) → ℂ := fun y => y.2.1
  let M : ℕ × (RightHalfPlane × RightHalfPlane) → ℂ := fun y => y.2.2
  have hL : Tendsto L p (𝓝 (z.1 : ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp tendsto_snd
  have hM : Tendsto M p (𝓝 (z.2 : ℂ)) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp tendsto_snd
  have hpos : 0 < ((z.1 : ℂ) + (z.2 : ℂ)).re := add_pos z.1.property z.2.property
  have hinv : Tendsto (fun y => (L y + M y)⁻¹) p (𝓝 (((z.1 : ℂ) + (z.2 : ℂ))⁻¹)) := by
    refine (hL.add hM).inv₀ ?_
    intro he
    rw [he, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨c, _, hc⟩ := window_profile_bound h R
  let b₁ := ‖(z.1 : ℂ)‖ + 1
  let b₂ := ‖(z.2 : ℂ)‖ + 1
  let K := Real.exp ((R : ℝ) * (b₁ ^ 2 + b₂ ^ 2) + (b₁ + b₂) * c)
  let bound (B : C(ℝ, ℝ)) := K * Real.exp (2 * (b₁ + b₂) * windowPathBound R B)
  have hcoef {f : ℕ × (RightHalfPlane × RightHalfPlane) → ℂ} {a : ℂ}
      (hf : Tendsto f p (𝓝 a)) : ∀ᶠ y in p, ‖f y‖ ≤ ‖a‖ + 1 := by
    filter_upwards [hf (Metric.ball_mem_nhds a zero_lt_one)] with y hy
    change f y ∈ Metric.ball a 1 at hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith only [norm_le_norm_sub_add (f y) a, hy]
  have hR : -(R : ℝ) ≤ R := (neg_nonpos.mpr R.coe_nonneg).trans R.coe_nonneg
  have hInt (Q : ℕ → C(ℝ, ℝ) → ℝ) (hQ : ∀ n, Measurable (Q n))
      (hQb : ∀ n B, |Q n B| ≤ c + windowPathBound R B)
      (hQt : ∀ B, Tendsto (fun n => Q n B) atTop (𝓝 (q B))) :
      Tendsto (fun y => (L y + M y)⁻¹ *
        ∫ B : C(ℝ, ℝ), windowExp R (L y) (M y) (B (-(R : ℝ))) (B R) (Q y.1 B) ∂W)
        p (𝓝 (windowTransform h R z.1 z.2)) := by
    refine hinv.mul (tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_)
    · exact Eventually.of_forall fun y => (Complex.continuous_exp.measurable.comp
        ((((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (ContinuousMap.measurable_eval (-(R : ℝ))))).add
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (ContinuousMap.measurable_eval (R : ℝ))))).sub measurable_const).add
                (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                  (hQ y.1))))).aestronglyMeasurable
    · filter_upwards [hcoef hL, hcoef hM] with y hy₁ hy₂
      exact Eventually.of_forall fun B => norm_windowExp_le R.coe_nonneg hy₁ hy₂
        (abs_eval_le_windowPathBound R B ⟨le_rfl, hR⟩)
        (abs_eval_le_windowPathBound R B ⟨hR, le_rfl⟩) (hQb y.1 B)
    · exact (integrable_exp_windowPathBound R _).const_mul K
    · apply Eventually.of_forall
      intro B
      have hqC := (Complex.continuous_ofReal.continuousAt.tendsto).comp
        ((hQt B).comp (tendsto_fst (g := 𝓝 z)))
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (((hL.mul_const _).add (hM.mul_const _)).sub
          ((hL.pow 2 |>.add (hM.pow 2)).const_mul _)
          |>.add ((hL.add hM).mul hqC))
  have hqnB (n : ℕ) (B : C(ℝ, ℝ)) : |qn n B| ≤ c + windowPathBound R B := by
    obtain ⟨x, hx, he⟩ := (isGreatest_windowGridMaximum h (S n) (hS n) B).1
    have hxi := window_grid_subset_of_closure hd n hx
    change |windowGridMaximum h (S n) (hS n) B| ≤ _
    rw [← he]
    exact (abs_sub _ _).trans (add_le_add (hc x hxi) (abs_eval_le_windowPathBound R B hxi))
  have hn := hInt qn (fun n => measurable_windowGridMaximum h (S n) (hS n)) hqnB
    (tendsto_windowGridMaximum h R S hS hm hd)
  have hw n := wedgeTransform_eq_windowGridWeight_of_le
    (⟨S n, hS n, fun x => h x⟩ : FiniteWedge) h (fun _ => rfl) R
    (window_radius_le_of_subset _ R (window_grid_subset_of_closure hd n))
  have hn' : Tendsto (fun y : ℕ × (RightHalfPlane × RightHalfPlane) =>
      wedgeTransform (⟨S y.1, hS y.1, fun x => h x⟩ : FiniteWedge) y.2.1 y.2.2)
      p (𝓝 (windowTransform h R z.1 z.2)) := by
    simpa only [hw, L, M] using hn
  have hf := hInt (fun _ => q) (fun _ => measurable_windowBarrierMaximum h R)
    (fun _ => abs_windowBarrierMaximum_le hc) (fun _ => tendsto_const_nhds)
  have hf' : Tendsto (fun y : ℕ × (RightHalfPlane × RightHalfPlane) =>
      windowTransform h R y.2.1 y.2.2) p (𝓝 (windowTransform h R z.1 z.2)) := hf
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_self] using hf'.dist hn'

/-- The window formula is the limit along every nested finite grid dense in its interval. -/
theorem tendsto_windowWedge_windowTransform (h : C(ℝ, ℝ)) (R : ℝ≥0)
    (S : ℕ → Finset ℝ) (hS : ∀ n, (S n).Nonempty) (hm : Monotone S)
    (hd : closure (⋃ n, (S n : Set ℝ)) = Icc (-(R : ℝ)) (R : ℝ))
    (lam mu : RightHalfPlane) :
    Tendsto (fun n => wedgeTransform (⟨S n, hS n, fun x => h x⟩ : FiniteWedge) lam mu)
      atTop (𝓝 (windowTransform h R lam mu)) := by
  have hh := tendstoLocallyUniformly_windowWedge_windowTransform h R S hS hm hd
  exact hh.tendstoLocallyUniformlyOn.tendsto_at (s := univ) (mem_univ (lam, mu))

end FPPFluctuations.Landscape.Transition
