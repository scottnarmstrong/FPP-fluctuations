module

public import FPPFluctuations.Landscape.Main.Transition.Extend.RealAxis
public import KPZDirectedLandscape.Frozen.Defs.WedgeScatterKernel
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
import FPPFluctuations.Frozen.Landscape.Roots.MqrCdfEqWedgeScatter

/-!
# The scattering kernel and Fredholm series of a barrier

The scattering kernel `A_r^h` (eq:scatter), the kernel `Q_r^h` (eq:Q) and the Fredholm
series (eq:Fred) for a barrier that is either a finite wedge or a parabolically bounded
continuous profile (landscape.tex lines 620–742). On a finite wedge every object reduces
definitionally to its frozen finite-wedge counterpart. The transform `barrierTransform`
is the one of `Transition.Extend.RealAxis`.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The double-contour integrand of the scattering kernel (eq:scatter, landscape.tex
lines 674–683). -/
@[expose] noncomputable def barrierScatterIntegrand {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a b : ℝ) : ℂ :=
  let lam := scatterContour a
  let mu := scatterContour b
  Complex.exp ((r : ℝ) * ((lam : ℂ) ^ 3 + (mu : ℂ) ^ 3) / 3 -
    ξ u.1 * (lam : ℂ) ^ 2 + ξ v.1 * (mu : ℂ) ^ 2 - u.2 * (lam : ℂ) - v.2 * (mu : ℂ)) *
    barrierTransform g lam mu * scatterTangent a * scatterTangent b /
      (2 * Real.pi * Complex.I) ^ 2

/-- The scattering kernel minus the ordered heat term (eq:Q, landscape.tex lines 674–683). -/
@[expose] noncomputable def barrierScatterKernel {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (u v : Fin m × ℝ) : ℝ :=
  (∫ a : ℝ, ∫ b : ℝ, barrierScatterIntegrand g r ξ u v a b).re -
    orderedHeat ξ hξ u.1 v.1 u.2 v.2

/-- The Fredholm series of the barrier kernel (eq:Fred, landscape.tex lines 685–691). -/
@[expose] noncomputable def barrierCdf {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ z, fredholmMinor (barrierScatterKernel g r ξ hξ) z ∂fredholmMinorMeasure b k

theorem barrierTransform_inl (f : FiniteWedge) (lam mu : RightHalfPlane) :
    barrierTransform (.inl f) lam mu = wedgeTransform f lam mu := rfl

theorem barrierTransform_inr (h : ParabolicBarrier) (lam mu : RightHalfPlane) :
    barrierTransform (.inr h) lam mu = profileTransform h lam mu := rfl

theorem barrierScatterIntegrand_inl {m : ℕ} (f : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) :
    barrierScatterIntegrand (.inl f) r ξ = wedgeScatterIntegrand f r ξ := rfl

/-- On a finite wedge the barrier kernel is the frozen finite-wedge scattering kernel. -/
theorem barrierScatterKernel_inl {m : ℕ} (f : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    barrierScatterKernel (.inl f) r ξ hξ = wedgeScatterKernel f r ξ hξ := rfl

/-- On a finite wedge the barrier Fredholm series is MQR's transition CDF. -/
theorem barrierCdf_inl {m : ℕ} (f : FiniteWedge) (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    barrierCdf (.inl f) r ξ hξ b = mqrCdf f r ξ hξ b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mqrCdf_eq_wedge_scatter f r ξ hξ b
  rw [h]
  rfl

end FPPFluctuations.Landscape.Transition
