module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
import FPPFluctuations.Landscape.Main.Transition.Extend.GraphLimit
import FPPFluctuations.Landscape.Main.Transition.Tail.WindowAndWedge
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability of the barrier scattering kernel

The hitting transform of a fixed barrier is holomorphic in each tilt, hence jointly
measurable. The double-contour integrand of eq:scatter is therefore jointly measurable in
the kernel arguments and both contour parameters, and the iterated contour integral and the
kernel `Q_r^h` of eq:Q are jointly measurable in the two kernel arguments
(landscape.tex lines 659–683).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem series_continuous_of_halfPlaneHolomorphic {g : RightHalfPlane → ℂ}
    (hg : halfPlaneHolomorphic g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨G, hG, he⟩ := hg z
  exact (hG.continuousAt.comp continuous_subtype_val.continuousAt).congr he

private theorem series_barrierTransform_holomorphic (g : FiniteWedge ⊕ ParabolicBarrier)
    (lam mu : RightHalfPlane) :
    halfPlaneHolomorphic (fun z => barrierTransform g z mu) ∧
      halfPlaneHolomorphic (barrierTransform g lam) := by
  rcases g with f | h
  · exact (wedgeTransform_analytic_and_bound 1 one_pos).1 f lam mu
  · exact profileTransform_halfPlaneHolomorphic h lam mu

/-- The hitting transform of a fixed barrier is jointly measurable in both tilts. -/
theorem measurable_barrierTransform (g : FiniteWedge ⊕ ParabolicBarrier) :
    Measurable (fun q : RightHalfPlane × RightHalfPlane => barrierTransform g q.1 q.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun l m => barrierTransform g l m)
    (fun m => series_continuous_of_halfPlaneHolomorphic
      (series_barrierTransform_holomorphic g m m).1)
    (fun l => (series_continuous_of_halfPlaneHolomorphic
      (series_barrierTransform_holomorphic g l l).2).measurable)

/-- The contour of eq:contour is continuous. -/
theorem continuous_scatterContour : Continuous scatterContour := by
  unfold scatterContour
  exact Continuous.subtype_mk (by fun_prop) _

private theorem series_measurable_scatterTangent : Measurable scatterTangent := by
  unfold scatterTangent
  fun_prop

private theorem series_measurable_scatterContour_val :
    Measurable (fun a : ℝ => ((scatterContour a : RightHalfPlane) : ℂ)) :=
  (continuous_subtype_val.comp continuous_scatterContour).measurable

/-- The scattering integrand of eq:scatter is jointly measurable in the kernel arguments
and both contour parameters. -/
theorem measurable_barrierScatterIntegrand {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) :
    Measurable (fun p : ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ × ℝ =>
      barrierScatterIntegrand g r ξ p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ × ℝ
  have hξ : Measurable ξ := Measurable.of_discrete
  have hl : Measurable (fun p : P => ((scatterContour p.2.1 : RightHalfPlane) : ℂ)) :=
    series_measurable_scatterContour_val.comp (measurable_fst.comp measurable_snd)
  have hm : Measurable (fun p : P => ((scatterContour p.2.2 : RightHalfPlane) : ℂ)) :=
    series_measurable_scatterContour_val.comp (measurable_snd.comp measurable_snd)
  have hT : Measurable (fun p : P =>
      barrierTransform g (scatterContour p.2.1) (scatterContour p.2.2)) :=
    (measurable_barrierTransform g).comp
      ((continuous_scatterContour.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (continuous_scatterContour.measurable.comp (measurable_snd.comp measurable_snd)))
  have hta : Measurable (fun p : P => scatterTangent p.2.1) :=
    series_measurable_scatterTangent.comp (measurable_fst.comp measurable_snd)
  have htb : Measurable (fun p : P => scatterTangent p.2.2) :=
    series_measurable_scatterTangent.comp (measurable_snd.comp measurable_snd)
  have hξu : Measurable (fun p : P => ((ξ p.1.1.1 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (hξ.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have hξv : Measurable (fun p : P => ((ξ p.1.2.1 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (hξ.comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hu : Measurable (fun p : P => ((p.1.1.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hv : Measurable (fun p : P => ((p.1.2.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  unfold barrierScatterIntegrand
  dsimp only
  have hexp : Measurable (fun p : P => Complex.exp (((r : ℝ) : ℂ) *
      (((scatterContour p.2.1 : RightHalfPlane) : ℂ) ^ 3 +
        ((scatterContour p.2.2 : RightHalfPlane) : ℂ) ^ 3) / 3 -
      ((ξ p.1.1.1 : ℝ) : ℂ) * ((scatterContour p.2.1 : RightHalfPlane) : ℂ) ^ 2 +
      ((ξ p.1.2.1 : ℝ) : ℂ) * ((scatterContour p.2.2 : RightHalfPlane) : ℂ) ^ 2 -
      ((p.1.1.2 : ℝ) : ℂ) * ((scatterContour p.2.1 : RightHalfPlane) : ℂ) -
      ((p.1.2.2 : ℝ) : ℂ) * ((scatterContour p.2.2 : RightHalfPlane) : ℂ))) :=
    Complex.measurable_exp.comp ((((((measurable_const.mul ((hl.pow_const 3).add
      (hm.pow_const 3))).div_const 3).sub (hξu.mul (hl.pow_const 2))).add
        (hξv.mul (hm.pow_const 2))).sub (hu.mul hl)).sub (hv.mul hm))
  exact (((hexp.mul hT).mul hta).mul htb).div_const _

/-- Ported from KPZDirectedLandscape@9facc8a (Apache-2.0):
`KPZFixedPoint/Domains/JointMeasurability.lean` (`domain_orderedHeat_measurable`). -/
private theorem series_measurable_orderedHeat {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Measurable (fun p : (Fin m × ℝ) × (Fin m × ℝ) =>
      orderedHeat ξ hξ p.1.1 p.2.1 p.1.2 p.2.2) := by
  classical
  let S := {p : (Fin m × ℝ) × (Fin m × ℝ) | p.1.1 < p.2.1}
  let H := fun p : (Fin m × ℝ) × (Fin m × ℝ) =>
    Real.exp (-((p.1.2 - p.2.2) ^ 2) / (4 * (ξ p.2.1 - ξ p.1.1))) /
      Real.sqrt (4 * Real.pi * (ξ p.2.1 - ξ p.1.1))
  have hS : MeasurableSet S :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      (MeasurableSet.of_discrete : MeasurableSet {p : Fin m × Fin m | p.1 < p.2})
  have hH : Measurable H := by
    have hξm : Measurable ξ := Measurable.of_discrete
    dsimp only [H]
    fun_prop
  have he : (fun p : (Fin m × ℝ) × (Fin m × ℝ) =>
      orderedHeat ξ hξ p.1.1 p.2.1 p.1.2 p.2.2) = S.indicator H := by
    funext p
    by_cases hp : p.1.1 < p.2.1
    · rw [orderedHeat, dite_eq_left hp, indicator_of_mem (show p ∈ S from hp)]
      rfl
    · rw [orderedHeat, dite_eq_right hp, indicator_of_notMem (show p ∉ S from hp)]
  exact he.symm ▸ hH.indicator hS

/-- The inner contour integral of eq:scatter is jointly measurable in the kernel arguments
and the outer contour parameter. -/
theorem stronglyMeasurable_barrierScatter_inner {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) :
    StronglyMeasurable (fun p : ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ =>
      ∫ b : ℝ, barrierScatterIntegrand g r ξ p.1.1 p.1.2 p.2 b) := by
  have h := (measurable_barrierScatterIntegrand g r ξ).comp
    (show Measurable (fun q : (((Fin m × ℝ) × (Fin m × ℝ)) × ℝ) × ℝ => (q.1.1, q.1.2, q.2))
      by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'

/-- The kernel `Q_r^h` of eq:Q is jointly strongly measurable in its two arguments. -/
theorem stronglyMeasurable_barrierScatterKernel {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    StronglyMeasurable (Function.uncurry (barrierScatterKernel g r ξ hξ)) := by
  have houter := (stronglyMeasurable_barrierScatter_inner g r ξ).integral_prod_right'
    (ν := (volume : Measure ℝ))
  have hre := Complex.continuous_re.measurable.comp houter.measurable
  exact (hre.sub (series_measurable_orderedHeat ξ hξ)).stronglyMeasurable

end FPPFluctuations.Landscape.Transition
