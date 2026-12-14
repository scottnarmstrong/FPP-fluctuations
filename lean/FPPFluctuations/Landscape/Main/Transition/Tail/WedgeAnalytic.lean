module

public import FPPFluctuations.Landscape.Main.Transition.Window.WindowAnalytic
import FPPFluctuations.Landscape.Main.Transition.Window.WindowWeight
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.TietzeExtension

/-! Separate holomorphy of a finite-wedge transform (landscape.tex line 640).
The finite grid maximum gives the same exponential majorant for the derivative
as the compact-window maximum. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem norm_wedge_exp_linear_le (l m : ℂ) (u v p : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ p) :
    ‖Complex.exp (l * (u : ℂ) + m * (v : ℂ))‖ ≤ Real.exp ((‖l‖ + ‖m‖) * p) := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.add_re]
  have h (z : ℂ) (x : ℝ) (hx : |x| ≤ p) : (z * (x : ℂ)).re ≤ ‖z‖ * p := by
    refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rw [add_mul]
  exact add_le_add (h l u hu) (h m v hv)

private theorem differentiable_wedge_linear_integral (R : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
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
    refine (norm_wedge_exp_linear_le z m (X B) (Y B) (p B) (hXb B) (hYb B)).trans ?_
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

private theorem halfPlaneHolomorphic_wedge_linear (R : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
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
  have hdI := differentiable_wedge_linear_integral R c hc X Y hX hY hXb hYb m
  exact ⟨_, ((hdZ.mul hdE.differentiableOn).mul hdI.differentiableOn).analyticOnNhd
    hU (l : ℂ) l.property, Eventually.of_forall fun _ => rfl⟩

/-- The two sections of the finite-wedge transform are holomorphic. -/
theorem wedgeTransform_tail_holomorphic (w : FiniteWedge) (lam mu : RightHalfPlane) :
    halfPlaneHolomorphic (fun z => wedgeTransform w z mu) ∧
      halfPlaneHolomorphic (wedgeTransform w lam) := by
  classical
  let : DiscreteTopology w.sites := Finite.instDiscreteTopology
  let H₀ : C(w.sites, ℝ) := ⟨w.height, continuous_of_discreteTopology⟩
  obtain ⟨H, hH⟩ := H₀.exists_extension' w.sites.finite_toSet.isClosed.isClosedEmbedding_subtypeVal
  have hw (x : w.sites) : w.height x = H x := (congrFun hH x).symm
  have hr : 0 ≤ wedgeRadius w := by
    unfold wedgeRadius
    exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  let R : ℝ≥0 := ⟨wedgeRadius w, hr⟩
  have hR (x : ℝ) (hx : x ∈ w.sites) : x ∈ Icc (-(R : ℝ)) R := by
    apply abs_le.mp
    change |x| ≤ wedgeRadius w
    unfold wedgeRadius
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs hx))
  let C := ∑ x ∈ w.sites, |H x|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Q := windowGridMaximum H w.sites w.nonempty
  have hQ (f : C(ℝ, ℝ)) : |Q f| ≤ C + windowPathBound R f := by
    obtain ⟨x, hx, he⟩ := (isGreatest_windowGridMaximum H w.sites w.nonempty f).1
    change H x - f x = Q f at he
    rw [← he]
    exact (abs_sub _ _).trans (add_le_add (Finset.single_le_sum (f := fun x => |H x|)
      (fun _ _ => abs_nonneg _) hx) (abs_eval_le_windowPathBound R f (hR x hx)))
  let X (f : C(ℝ, ℝ)) := f (-(R : ℝ)) + Q f
  let Y (f : C(ℝ, ℝ)) := f R + Q f
  have hX : Measurable X := (ContinuousMap.measurable_eval _).add (measurable_windowGridMaximum _ _ _)
  have hY : Measurable Y := (ContinuousMap.measurable_eval _).add (measurable_windowGridMaximum _ _ _)
  have hb (x : ℝ) (hx : x ∈ Icc (-(R : ℝ)) (R : ℝ)) (f : C(ℝ, ℝ)) :
      |f x + Q f| ≤ C + 2 * windowPathBound R f := by
    linarith only [abs_eval_le_windowPathBound R f hx, hQ f, abs_add_le (f x) (Q f)]
  have he : -(R : ℝ) ≤ R := by linarith [R.coe_nonneg]
  have hXb : ∀ f, |X f| ≤ C + 2 * windowPathBound R f := hb _ ⟨le_rfl, he⟩
  have hYb : ∀ f, |Y f| ≤ C + 2 * windowPathBound R f := hb _ ⟨he, le_rfl⟩
  have hlin (l m : RightHalfPlane) :
      wedgeTransform w l m =
        (((l : ℂ) + (m : ℂ))⁻¹ * Complex.exp (-(R : ℝ) * ((l : ℂ) ^ 2 + (m : ℂ) ^ 2))) *
          ∫ f : C(ℝ, ℝ), Complex.exp ((l : ℂ) * X f + (m : ℂ) * Y f)
            ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
    rw [wedgeTransform_eq_windowGridWeight w H hw, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with f
    unfold windowExp
    rw [← Complex.exp_add]
    congr 1
    simp only [X, Y, Q, show (R : ℝ) = wedgeRadius w from rfl]
    push_cast
    ring
  constructor
  · simp_rw [hlin]
    exact halfPlaneHolomorphic_wedge_linear R C hC X Y hX hY hXb hYb mu
  · change halfPlaneHolomorphic (fun z => wedgeTransform w lam z)
    simp_rw [hlin]
    convert halfPlaneHolomorphic_wedge_linear R C hC Y X hY hX hYb hXb lam using 1
    funext z
    congr 1
    · rw [add_comm (lam : ℂ), add_comm ((lam : ℂ) ^ 2)]
    · apply integral_congr_ae
      exact Eventually.of_forall fun f => congrArg Complex.exp
        (add_comm ((lam : ℂ) * (X f : ℂ)) ((z : ℂ) * (Y f : ℂ)))

end FPPFluctuations.Landscape.Transition
