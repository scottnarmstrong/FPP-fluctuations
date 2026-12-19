module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
import FPPFluctuations.Landscape.Main.Transition.Contour.Estimates
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reality of the barrier scattering kernel

The hitting transforms commute with complex conjugation of both tilts, and the reflected
contour conjugates the integrand, so the double contour integral of eq:scatter is real
(landscape.tex lines 626–683).
-/

public section

open MeasureTheory Set ComplexConjugate
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The conjugate of a point of the open right half-plane. -/
private noncomputable def kernelConj (z : RightHalfPlane) : RightHalfPlane :=
  ⟨conj (z : ℂ), by simpa using z.2⟩

private theorem wedgeTransformIntegrand_kernelConj (f : FiniteWedge) (lam mu : RightHalfPlane)
    (z : ℝ) (w : wedgeGrid f → ℝ) :
    wedgeTransformIntegrand f (kernelConj lam) (kernelConj mu) z w =
      conj (wedgeTransformIntegrand f lam mu z w) := by
  unfold wedgeTransformIntegrand kernelConj
  dsimp only
  split_ifs
  · simp only [← Complex.exp_conj, map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal]
  · simp only [map_zero]

private theorem wedgeTransform_kernelConj (f : FiniteWedge) (lam mu : RightHalfPlane) :
    wedgeTransform f (kernelConj lam) (kernelConj mu) = conj (wedgeTransform f lam mu) := by
  unfold wedgeTransform
  simp_rw [wedgeTransformIntegrand_kernelConj, integral_conj]

private theorem windowTransform_kernelConj (h : C(ℝ, ℝ)) (R : NNReal) (lam mu : RightHalfPlane) :
    windowTransform h R (kernelConj lam) (kernelConj mu) = conj (windowTransform h R lam mu) := by
  unfold windowTransform kernelConj
  simp only [← integral_conj, ← Complex.exp_conj, map_mul, map_inv₀, map_add, map_sub, map_pow,
    Complex.conj_ofReal]

private theorem profileTransform_kernelConj (h : ParabolicBarrier) (lam mu : RightHalfPlane) :
    profileTransform h (kernelConj lam) (kernelConj mu) = conj (profileTransform h lam mu) := by
  unfold profileTransform
  simp only [windowTransform_kernelConj, map_add, Complex.conj_tsum, map_sub]

/-- The hitting transforms commute with conjugation of both tilts. -/
theorem barrierTransform_conj (g : FiniteWedge ⊕ ParabolicBarrier) (lam mu : RightHalfPlane) :
    barrierTransform g ⟨starRingEnd ℂ lam, by simpa using lam.2⟩
        ⟨starRingEnd ℂ mu, by simpa using mu.2⟩ =
      starRingEnd ℂ (barrierTransform g lam mu) := by
  rcases g with f | h
  · exact wedgeTransform_kernelConj f lam mu
  · exact profileTransform_kernelConj h lam mu

private theorem scatterContour_neg_eq_kernelConj (a : ℝ) :
    scatterContour (-a) = kernelConj (scatterContour a) :=
  Subtype.ext (scatterContour_neg a)

/-- Reflecting both contour parameters conjugates the scattering integrand. -/
theorem barrierScatterIntegrand_neg {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a b : ℝ) :
    barrierScatterIntegrand g r ξ u v (-a) (-b) =
      conj (barrierScatterIntegrand g r ξ u v a b) := by
  have hT := barrierTransform_conj g (scatterContour a) (scatterContour b)
  have hden : ((2 : ℂ) * (Real.pi : ℂ) * -Complex.I) ^ 2 = (2 * (Real.pi : ℂ) * Complex.I) ^ 2 := by
    ring
  unfold barrierScatterIntegrand
  rw [scatterContour_neg_eq_kernelConj, scatterContour_neg_eq_kernelConj, scatterTangent_neg,
    scatterTangent_neg]
  change _ = conj (_ * _ * _ * _ / _)
  simp only [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, hden,
    ← Complex.exp_conj, map_add, map_sub, map_ofNat]
  simp only [kernelConj] at hT ⊢
  rw [hT]
  ring

/-- The double contour integral of the scattering integrand is real. -/
theorem ofReal_re_barrierScatter_integral {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    (((∫ a : ℝ, ∫ b : ℝ, barrierScatterIntegrand g r ξ u v a b).re : ℝ) : ℂ) =
      ∫ a : ℝ, ∫ b : ℝ, barrierScatterIntegrand g r ξ u v a b := by
  rw [← Complex.conj_eq_iff_re, ← integral_conj]
  simp_rw [← integral_conj, ← barrierScatterIntegrand_neg]
  rw [← integral_neg_eq_self]
  congr 1
  funext a
  rw [neg_neg]
  exact integral_neg_eq_self (fun b => barrierScatterIntegrand g r ξ u v a b) volume

end FPPFluctuations.Landscape.Transition
