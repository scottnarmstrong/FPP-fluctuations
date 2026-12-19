module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
import FPPFluctuations.Landscape.Main.Transition.Series.Measurability
import FPPFluctuations.Landscape.Main.Transition.Envelope.Integrand
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of the barrier scattering kernels

If the hitting transforms converge on the contour `ℭ` and the times converge, the
scattering kernels converge pointwise. The uniform product majorant of the integrand,
valid for barriers below a fixed parabola and times in a compact subinterval of `(0, ∞)`,
dominates both contour integrals of eq:scatter (landscape.tex lines 674–683, 706–708).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem series_tendsto_barrierScatterIntegrand {m : ℕ} {ι : Type*} {l : Filter ι}
    (ξ : Fin m → ℝ) {g : ι → FiniteWedge ⊕ ParabolicBarrier} {r : ι → Set.Ioi (0 : ℝ)}
    (g₀ : FiniteWedge ⊕ ParabolicBarrier) (r' : Set.Ioi (0 : ℝ))
    (hrt : Tendsto (fun i => (r i : ℝ)) l (𝓝 (r' : ℝ))) (u v : Fin m × ℝ) (a b : ℝ)
    (hT : Tendsto (fun i => barrierTransform (g i) (scatterContour a) (scatterContour b)) l
      (𝓝 (barrierTransform g₀ (scatterContour a) (scatterContour b)))) :
    Tendsto (fun i => barrierScatterIntegrand (g i) (r i) ξ u v a b) l
      (𝓝 (barrierScatterIntegrand g₀ r' ξ u v a b)) := by
  unfold barrierScatterIntegrand
  dsimp only
  have hc : Tendsto (fun i => (((r i : ℝ)) : ℂ)) l (𝓝 ((r' : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hrt
  have harg := ((((((hc.mul_const (((scatterContour a : RightHalfPlane) : ℂ) ^ 3 +
    ((scatterContour b : RightHalfPlane) : ℂ) ^ 3)).div_const 3).sub_const
      ((ξ u.1 : ℂ) * ((scatterContour a : RightHalfPlane) : ℂ) ^ 2)).add_const
      ((ξ v.1 : ℂ) * ((scatterContour b : RightHalfPlane) : ℂ) ^ 2)).sub_const
      ((u.2 : ℂ) * ((scatterContour a : RightHalfPlane) : ℂ))).sub_const
      ((v.2 : ℂ) * ((scatterContour b : RightHalfPlane) : ℂ)))
  exact ((((Complex.continuous_exp.continuousAt.tendsto.comp harg).mul hT).mul_const _).mul_const
    _).div_const _

/-- Pointwise convergence of the scattering kernels `Q_r^h` of eq:Q from convergence of the
hitting transforms on the contour and of the times, for barriers below a fixed parabola and
times in a compact subinterval of `(0, ∞)` (landscape.tex lines 674–683, 706–708). -/
theorem tendsto_barrierScatterKernel_of_tendsto {m : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (M c r₀ r₁ : ℝ) (hc : 0 < c) (hr₀ : 0 < r₀)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    {g : ι → FiniteWedge ⊕ ParabolicBarrier} {r : ι → Set.Ioi (0 : ℝ)}
    (g₀ : FiniteWedge ⊕ ParabolicBarrier) (r' : Set.Ioi (0 : ℝ))
    (hg : ∀ᶠ i in l, barrier_below_parabola (g i) M c)
    (hr : ∀ᶠ i in l, (r i : ℝ) ∈ Set.Icc r₀ r₁)
    (hrt : Tendsto (fun i => (r i : ℝ)) l (𝓝 (r' : ℝ)))
    (hT : ∀ a b : ℝ,
      Tendsto (fun i => barrierTransform (g i) (scatterContour a) (scatterContour b)) l
        (𝓝 (barrierTransform g₀ (scatterContour a) (scatterContour b))))
    (u v : Fin m × ℝ) :
    Tendsto (fun i => barrierScatterKernel (g i) (r i) ξ hξ u v) l
      (𝓝 (barrierScatterKernel g₀ r' ξ hξ u v)) := by
  obtain ⟨E, hE, hE0, hmaj⟩ :=
    exists_barrierScatterIntegrand_exp_majorant M c r₀ r₁ (min u.2 v.2) hc hr₀ ξ
  let e := Real.exp (-u.2) * Real.exp (-v.2)
  have he : 0 ≤ e := by positivity
  have hbd : ∀ᶠ i in l, ∀ a b, ‖barrierScatterIntegrand (g i) (r i) ξ u v a b‖ ≤
      e * E a * E b := by
    filter_upwards [hg, hr] with i hgi hri
    exact hmaj (g i) hgi (r i) hri u v (min_le_left _ _) (min_le_right _ _)
  have hlim (a b : ℝ) := series_tendsto_barrierScatterIntegrand ξ g₀ r' hrt u v a b (hT a b)
  have hmeas (i : ι) (a : ℝ) :
      AEStronglyMeasurable (barrierScatterIntegrand (g i) (r i) ξ u v a) volume :=
    ((measurable_barrierScatterIntegrand (g i) (r i) ξ).comp
      (show Measurable (fun b : ℝ => ((u, v), a, b)) by fun_prop)).aestronglyMeasurable
  have hinner (a : ℝ) : Tendsto (fun i => ∫ b, barrierScatterIntegrand (g i) (r i) ξ u v a b) l
      (𝓝 (∫ b, barrierScatterIntegrand g₀ r' ξ u v a b)) :=
    tendsto_integral_filter_of_dominated_convergence (fun b => e * E a * E b)
      (Eventually.of_forall fun i => hmeas i a)
      (hbd.mono fun i hi => Eventually.of_forall fun b => hi a b)
      (hE.const_mul (e * E a)) (Eventually.of_forall fun b => hlim a b)
  have hinner_bd : ∀ᶠ i in l, ∀ a,
      ‖∫ b, barrierScatterIntegrand (g i) (r i) ξ u v a b‖ ≤ (e * ∫ b, E b) * E a := by
    filter_upwards [hbd] with i hi a
    refine (norm_integral_le_of_norm_le (hE.const_mul (e * E a))
      (Eventually.of_forall (hi a))).trans_eq ?_
    rw [integral_const_mul]
    ring
  have houter : Tendsto (fun i => ∫ a, ∫ b, barrierScatterIntegrand (g i) (r i) ξ u v a b) l
      (𝓝 (∫ a, ∫ b, barrierScatterIntegrand g₀ r' ξ u v a b)) :=
    tendsto_integral_filter_of_dominated_convergence (fun a => (e * ∫ b, E b) * E a)
      (Eventually.of_forall fun i =>
        ((stronglyMeasurable_barrierScatter_inner (g i) (r i) ξ).comp_measurable
          (show Measurable (fun a : ℝ => ((u, v), a)) by fun_prop)).aestronglyMeasurable)
      (hinner_bd.mono fun i hi => Eventually.of_forall hi)
      (hE.const_mul _) (Eventually.of_forall hinner)
  exact ((Complex.continuous_re.continuousAt.tendsto.comp houter).sub_const _)

end FPPFluctuations.Landscape.Transition
