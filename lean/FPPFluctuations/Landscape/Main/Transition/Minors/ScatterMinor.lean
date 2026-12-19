module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Transition.Contour.Barrier
public import FPPFluctuations.Landscape.Main.Transition.Minors.ScatterExpand
public import FPPFluctuations.Landscape.Main.Transition.Stopped.Barrier
import FPPFluctuations.Landscape.Main.Transition.Envelope.Integrand
import FPPFluctuations.Landscape.Main.Transition.Stopped.Complex
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Expected minors of the stopped scattering part

Apply `eq:stop` to any minor of `A_{R-σ}^{h_σ}`: with one contour variable per row and per
column, the only random part of the integrand of the minor is `exp ((R - σ) Λ) det [·]`,
whose expectation `eq:stop` computes. Since `R - σ ≥ η` and the stopped barrier lies below
the parabola for every field, the uniform contour majorant justifies exchanging the
expectation with the contour integrals (landscape.tex §6.3, lines 726–731).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem scatterMinor_stoppedBarrier_below (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T : ℝ) (hD : barrier_below_parabola (.inl f) D c) (K : Field) :
    barrier_below_parabola (stoppedBarrier f c D T K) D c := by
  by_cases ht : 0 < parabolaStop K f c D T
  · rw [stoppedBarrier_of_pos ht]
    exact fun x => parabolaStop_below_parabola K f c D T ht x
  · rw [stoppedBarrier_of_not_pos ht]
    exact hD

/-- The expected minor of the scattering part of the stopped kernel is the corresponding
minor at the start (landscape.tex §6.3, lines 726–731). -/
theorem integral_stopped_scatterMinor {m j : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T η : ℝ) (hT : 0 < T) (hη : 0 < η)
    (hD : barrier_below_parabola (.inl f) D c) (ξ : Fin m → ℝ)
    (w w' : Fin j → Fin m × ℝ) :
    let X := fun K : Field => (Matrix.of fun i l => barrierScatterPart (stoppedBarrier f c D T K)
      (stopRemaining f c D T η hT hη K) ξ (w i) (w' l)).det
    Integrable X (μ : Measure Field) ∧
      ∫ K, X K ∂(μ : Measure Field) = (Matrix.of fun i l => barrierScatterPart (.inl f)
        ⟨T + η, add_pos hT hη⟩ ξ (w i) (w' l)).det := by
  intro X
  classical
  -- a common lower bound for the heights of the rows and columns
  let B : ℝ := -(∑ i, |(w i).2| + ∑ l, |(w' l).2|)
  have hBw : ∀ i, B ≤ (w i).2 := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |(w i).2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := Finset.sum_nonneg (s := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
      abs_nonneg (w' l).2
    have h3 := neg_abs_le (w i).2
    simp only [B]
    linarith
  have hBw' : ∀ l, B ≤ (w' l).2 := fun l => by
    have h1 := Finset.single_le_sum (f := fun l => |(w' l).2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
    have h2 := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      abs_nonneg (w i).2
    have h3 := neg_abs_le (w' l).2
    simp only [B]
    linarith
  obtain ⟨E, hE, hE0, hmaj⟩ :=
    exists_barrierScatterIntegrand_exp_majorant (m := m) D c η (T + η) B c.2 hη ξ
  let C : ℝ := Real.exp (-B) * Real.exp (-B)
  have hFE : ∀ g : FiniteWedge ⊕ ParabolicBarrier, barrier_below_parabola g D c →
      ∀ r : Set.Ioi (0 : ℝ), (r : ℝ) ∈ Icc η (T + η) →
      ∀ i l a b, ‖barrierScatterIntegrand g r ξ (w i) (w' l) a b‖ ≤ C * E a * E b := by
    intro g hg r hr i l a b
    refine (hmaj g hg r hr (w i) (w' l) (hBw i) (hBw' l) a b).trans ?_
    have h1 : Real.exp (-(w i).2) ≤ Real.exp (-B) := Real.exp_le_exp.2 (by linarith [hBw i])
    have h2 : Real.exp (-(w' l).2) ≤ Real.exp (-B) := Real.exp_le_exp.2 (by linarith [hBw' l])
    have h12 := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (hE0 a)) (hE0 b)
  -- the stopped integrand
  let Φ : Field → (Fin j → ℝ) × (Fin j → ℝ) → ℂ := fun K z =>
    scatterMinorIntegrand ξ w w' ((stopRemaining f c D T η hT hη K : ℝ) : ℂ)
      (barrierTransform (stoppedBarrier f c D T K)) z
  have hr : ∀ K, ((stopRemaining f c D T η hT hη K : ℝ)) ∈ Icc η (T + η) := fun K =>
    ⟨le_stopRemaining f c D T η hT hη K, by
      rw [stopRemaining_coe]
      linarith [(parabolaStop_mem_Icc K f c D T hT).1]⟩
  have hK := fun K => scatterMinor_det_eq_integral (stoppedBarrier f c D T K)
    (stopRemaining f c D T η hT hη K) ξ w w' hE C
    (hFE _ (scatterMinor_stoppedBarrier_below f c D T hD K) _ (hr K))
  have h0 := scatterMinor_det_eq_integral (.inl f) ⟨T + η, add_pos hT hη⟩ ξ w w' hE C
    (hFE _ hD _ ⟨by simp only; linarith, le_rfl⟩)
  -- joint integrability over the field and the contour variables
  have hP : Integrable (fun z : (Fin j → ℝ) × (Fin j → ℝ) =>
      (∏ i, E (z.1 i)) * ∏ l, E (z.2 l)) (volume.prod volume) :=
    (Integrable.fintype_prod (f := fun _ => E) (μ := fun _ => volume) fun _ => hE).mul_prod
      (Integrable.fintype_prod (f := fun _ => E) (μ := fun _ => volume) fun _ => hE)
  have hmeas : Measurable (Function.uncurry Φ) :=
    measurable_scatterMinorIntegrand ξ w w'
      (t := fun K => ((T + η - parabolaStop K f c D T : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp (measurable_const.sub (measurable_parabolaStop f c D T)))
      (Bf := fun p => barrierTransform (stoppedBarrier f c D T p.1) p.2.1 p.2.2)
      (measurable_stoppedBarrierTransform f c D T hT)
  have hjoint :
      Integrable (Function.uncurry Φ) ((μ : Measure Field).prod (volume.prod volume)) := by
    refine Integrable.mono'
      (((integrable_const (1 : ℝ)).mul_prod hP).const_mul
        ((Fintype.card (Equiv.Perm (Fin j)) : ℝ) * C ^ j))
      hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [one_mul]
    exact (hK p.1).1 p.2
  have hint : Integrable (fun K => ∫ z, Φ K z ∂(volume.prod volume)) (μ : Measure Field) :=
    hjoint.integral_prod_left
  have hXc : ∀ K, ((X K : ℝ) : ℂ) = ∫ z, Φ K z ∂(volume.prod volume) := fun K => (hK K).2
  refine ⟨hint.re.congr (ae_of_all _ fun K => ?_), ?_⟩
  · change RCLike.re (∫ z, Φ K z ∂(volume.prod volume)) = X K
    rw [← hXc K]
    exact Complex.ofReal_re (X K)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hXc]
  rw [integral_integral_swap hjoint, h0.2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨-, hstop⟩ := integral_stopped_det μ hμ f c D T (T + η) hT (by linarith) hD
    (fun i => scatterContour (z.1 i)) (fun l => scatterContour (z.2 l))
  simp only [Φ, scatterMinorIntegrand]
  rw [integral_const_mul]
  exact congrArg _ hstop

end FPPFluctuations.Landscape.Transition
