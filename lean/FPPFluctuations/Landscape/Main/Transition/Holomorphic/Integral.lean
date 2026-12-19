module

public import FPPFluctuations.Landscape.Main.Transition.Holomorphic.ZeroExt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Integrals of uniformly locally bounded families of half-plane holomorphic functions are
half-plane holomorphic (landscape.tex §6.3, line 722). -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Positive real increments `1 / (n + 1)` tend to zero in the punctured complex neighbourhood. -/
private theorem holomorphicIntegral_tendsto_increment :
    Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Complex.ofReal_zero] at h
  · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
    positivity

/-- A pointwise derivative of an a.e.-strongly measurable family is a.e.-strongly measurable. -/
private theorem holomorphicIntegral_deriv_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : ℂ → Ω → ℂ} {x₀ : ℂ}
    (hmeas : ∀ n : ℕ, AEStronglyMeasurable (H (x₀ + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))) P)
    (hmeas₀ : AEStronglyMeasurable (H x₀) P)
    (hdiff : ∀ ω, DifferentiableAt ℂ (fun z => H z ω) x₀) :
    AEStronglyMeasurable (fun ω => deriv (fun z => H z ω) x₀) P := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) ω => ((((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))⁻¹ •
      (H (x₀ + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) ω - H x₀ ω))
    (fun n => ((hmeas n).sub hmeas₀).const_smul
      ((((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))⁻¹) (ae_of_all _ fun ω => ?_)
  exact (hdiff ω).hasDerivAt.tendsto_slope_zero.comp holomorphicIntegral_tendsto_increment

/-- Integrals of half-plane holomorphic random functions that are uniformly bounded on compact
sets are half-plane holomorphic (landscape.tex §6.3, line 722). -/
theorem halfPlaneHolomorphic_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → RightHalfPlane → ℂ}
    (hmeas : ∀ z, AEStronglyMeasurable (fun ω => F ω z) P)
    (hhol : ∀ ω, halfPlaneHolomorphic (F ω))
    (hbound : ∀ L : Set RightHalfPlane, IsCompact L → ∃ C : ℝ, ∀ ω, ∀ z ∈ L, ‖F ω z‖ ≤ C) :
    halfPlaneHolomorphic (fun z => ∫ ω, F ω z ∂P) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  let H : ℂ → Ω → ℂ := fun z ω => rightHalfPlaneZeroExt (F ω) z
  have hHd : ∀ ω, DifferentiableOn ℂ (fun z => H z ω) U := fun ω =>
    (halfPlaneHolomorphic_iff_differentiableOn_zeroExt _).1 (hhol ω)
  have hHmeas : ∀ z ∈ U, AEStronglyMeasurable (H z) P := fun z hz => by
    simpa only [H, rightHalfPlaneZeroExt_of_re_pos _ hz] using hmeas ⟨z, hz⟩
  rw [halfPlaneHolomorphic_iff_differentiableOn_zeroExt]
  have heq : EqOn (rightHalfPlaneZeroExt fun z => ∫ ω, F ω z ∂P) (fun z => ∫ ω, H z ω ∂P) U :=
    fun z hz => by
      simp only [H, rightHalfPlaneZeroExt_of_re_pos _ hz]
  refine DifferentiableOn.congr (fun x₀ hx₀ => ?_) heq
  have hx₀' : 0 < x₀.re := hx₀
  set r : ℝ := x₀.re / 4 with hr
  have hr0 : 0 < r := by positivity
  have hball : closedBall x₀ (2 * r) ⊆ U := fun w hw => by
    have h1 : |x₀.re - w.re| ≤ ‖x₀ - w‖ := by
      simpa using Complex.abs_re_le_norm (x₀ - w)
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
    have h2 := (abs_le.1 (h1.trans hw)).2
    show 0 < w.re
    linarith
  -- the uniform bound on the compact disc of radius `2r`
  have hL : IsCompact (Subtype.val ⁻¹' closedBall x₀ (2 * r) : Set RightHalfPlane) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    convert isCompact_closedBall x₀ (2 * r) using 1
    exact inter_eq_left.2 hball
  obtain ⟨C, hC⟩ := hbound _ hL
  have hHC : ∀ ω, ∀ w ∈ closedBall x₀ (2 * r), ‖H w ω‖ ≤ C := fun ω w hw => by
    simpa only [H, rightHalfPlaneZeroExt_of_re_pos _ (hball hw)] using hC ω ⟨w, hball hw⟩ hw
  have hdiffAt : ∀ ω, ∀ x ∈ U, DifferentiableAt ℂ (fun z => H z ω) x := fun ω x hx =>
    (hHd ω).differentiableAt (isOpen_rightHalfPlane_carrier.mem_nhds hx)
  have hballU : ball x₀ r ⊆ U := fun x hx =>
    hball (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hx)
  -- Cauchy estimates for the derivatives on the disc of radius `r`
  have hderiv : ∀ ω, ∀ x ∈ ball x₀ r, ‖deriv (fun z => H z ω) x‖ ≤ C / r := by
    intro ω x hx
    have hsub : closedBall x r ⊆ closedBall x₀ (2 * r) := fun w hw => by
      rw [mem_closedBall] at hw ⊢
      have := dist_triangle w x x₀
      rw [mem_ball] at hx
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 ?_ fun w hw =>
      hHC ω w (hsub (sphere_subset_closedBall hw))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball x hr0.ne']
    exact (hHd ω).mono (hsub.trans hball)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := H) (F' := fun x ω => deriv (fun z => H z ω) x) (bound := fun _ => C / r)
    (ball_mem_nhds x₀ hr0)
    (Filter.mem_of_superset (isOpen_rightHalfPlane_carrier.mem_nhds hx₀) hHmeas)
    (Integrable.of_bound (hHmeas x₀ hx₀) C
      (ae_of_all _ fun ω => hHC ω x₀ (mem_closedBall_self (by positivity))))
    (holomorphicIntegral_deriv_aestronglyMeasurable
      (fun n => hHmeas _ (by
        show 0 < (x₀ + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)).re
        rw [Complex.add_re, Complex.ofReal_re]
        positivity))
      (hHmeas x₀ hx₀) fun ω => hdiffAt ω x₀ hx₀)
    (ae_of_all _ fun ω x hx => hderiv ω x hx) (integrable_const _)
    (ae_of_all _ fun ω x hx => (hdiffAt ω x (hballU hx)).hasDerivAt)
  exact hmain.2.differentiableAt.differentiableWithinAt

end FPPFluctuations.Landscape.Transition

end
