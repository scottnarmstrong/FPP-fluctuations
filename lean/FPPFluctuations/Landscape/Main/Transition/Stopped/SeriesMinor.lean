module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Transition.Minors.ScatterExpand
public import FPPFluctuations.Landscape.Main.Transition.Stopped.Barrier
import FPPFluctuations.Landscape.Main.Transition.Cofactors.Expectation
import FPPFluctuations.Landscape.Main.Transition.Minors.ScatterMinor
import FPPFluctuations.Landscape.Main.Transition.Series.Measurability

/-!
# Expected minors of the stopped kernel

Every sampled minor of the stopped kernel `Q_{R-σ}^{h_σ}` has expectation equal to the
corresponding minor of `Q_R^f`: the minors of the scattering part have the right expectation,
the heat term of eq:Q is deterministic, and expanding in complementary minors gives the
assertion for `Q` (landscape.tex §6.3, lines 726–729). The stopped kernel is also jointly
measurable in the field and its arguments, as needed for the exchange of the expectation with
the threshold integrals.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The expected sampled minor of the stopped kernel `Q_{R-σ}^{h_σ}` is the corresponding minor
of `Q_R^f` (landscape.tex §6.3, lines 726–729). -/
theorem integral_stopped_fredholmMinor {m k : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T η : ℝ) (hT : 0 < T) (hη : 0 < η)
    (hD : barrier_below_parabola (.inl f) D c) (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (z : Fin k → Fin m × ℝ) :
    Integrable (fun K => fredholmMinor (barrierScatterKernel (stoppedBarrier f c D T K)
      (stopRemaining f c D T η hT hη K) ξ hξ) z) (μ : Measure Field) ∧
    ∫ K, fredholmMinor (barrierScatterKernel (stoppedBarrier f c D T K)
      (stopRemaining f c D T η hT hη K) ξ hξ) z ∂(μ : Measure Field) =
      fredholmMinor (barrierScatterKernel (.inl f) ⟨T + η, add_pos hT hη⟩ ξ hξ) z := by
  let H : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i l =>
    -orderedHeat ξ hξ (z i).1 (z l).1 (z i).2 (z l).2
  have hsplit : ∀ (g : FiniteWedge ⊕ ParabolicBarrier) (r : Set.Ioi (0 : ℝ)),
      fredholmMinor (barrierScatterKernel g r ξ hξ) z =
        ((Matrix.of fun i l => barrierScatterPart g r ξ (z i) (z l)) + H).det := by
    intro g r
    unfold fredholmMinor
    congr 1
  simp_rw [hsplit]
  exact integral_det_add_of_integral_minors _ _ H fun _ u v =>
    integral_stopped_scatterMinor μ hμ f c D T η hT hη hD ξ (z ∘ u) (z ∘ v)

/-- The stopped scattering integrand is jointly measurable in the field, the kernel arguments
and both contour parameters. -/
private theorem stoppedSeries_measurable_integrand {m : ℕ} (f : FiniteWedge)
    (c : Set.Ioi (0 : ℝ)) (D T η : ℝ) (hT : 0 < T) (hη : 0 < η) (ξ : Fin m → ℝ) :
    Measurable (fun p : (Field × ((Fin m × ℝ) × (Fin m × ℝ))) × ℝ × ℝ =>
      barrierScatterIntegrand (stoppedBarrier f c D T p.1.1) (stopRemaining f c D T η hT hη p.1.1)
        ξ p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let P := (Field × ((Fin m × ℝ) × (Fin m × ℝ))) × ℝ × ℝ
  have hξ : Measurable ξ := Measurable.of_discrete
  have hc : Measurable (fun a : ℝ => ((scatterContour a : RightHalfPlane) : ℂ)) :=
    (continuous_subtype_val.comp continuous_scatterContour).measurable
  have htan : Measurable scatterTangent := by
    unfold scatterTangent
    fun_prop
  have hl : Measurable (fun p : P => ((scatterContour p.2.1 : RightHalfPlane) : ℂ)) :=
    hc.comp (measurable_fst.comp measurable_snd)
  have hm : Measurable (fun p : P => ((scatterContour p.2.2 : RightHalfPlane) : ℂ)) :=
    hc.comp (measurable_snd.comp measurable_snd)
  have hr0 : Measurable (fun K : Field => ((stopRemaining f c D T η hT hη K : ℝ))) := by
    simp_rw [stopRemaining_coe]
    exact measurable_const.sub (measurable_parabolaStop f c D T)
  have hr : Measurable (fun p : P =>
      (((stopRemaining f c D T η hT hη p.1.1 : ℝ)) : ℂ)) :=
    Complex.measurable_ofReal.comp (hr0.comp (measurable_fst.comp measurable_fst))
  have hin : Measurable (fun p : P => (p.1.1, scatterContour p.2.1, scatterContour p.2.2)) := by
    have h1 : Measurable (fun p : P => p.1.1) := measurable_fst.comp measurable_fst
    have h2 : Measurable (fun p : P => scatterContour p.2.1) :=
      continuous_scatterContour.measurable.comp (measurable_fst.comp measurable_snd)
    have h3 : Measurable (fun p : P => scatterContour p.2.2) :=
      continuous_scatterContour.measurable.comp (measurable_snd.comp measurable_snd)
    exact h1.prodMk (h2.prodMk h3)
  have hB := (measurable_stoppedBarrierTransform f c D T hT).comp hin
  simp only [Function.comp_def] at hB
  have hta : Measurable (fun p : P => scatterTangent p.2.1) :=
    htan.comp (measurable_fst.comp measurable_snd)
  have htb : Measurable (fun p : P => scatterTangent p.2.2) :=
    htan.comp (measurable_snd.comp measurable_snd)
  have hξu : Measurable (fun p : P => ((ξ p.1.2.1.1 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (hξ.comp (measurable_fst.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hξv : Measurable (fun p : P => ((ξ p.1.2.2.1 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (hξ.comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hu : Measurable (fun p : P => ((p.1.2.1.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_snd.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hv : Measurable (fun p : P => ((p.1.2.2.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  unfold barrierScatterIntegrand
  dsimp only
  have hexp : Measurable (fun p : P => Complex.exp
      ((((stopRemaining f c D T η hT hη p.1.1 : ℝ)) : ℂ) *
      (((scatterContour p.2.1 : RightHalfPlane) : ℂ) ^ 3 +
        ((scatterContour p.2.2 : RightHalfPlane) : ℂ) ^ 3) / 3 -
      ((ξ p.1.2.1.1 : ℝ) : ℂ) * ((scatterContour p.2.1 : RightHalfPlane) : ℂ) ^ 2 +
      ((ξ p.1.2.2.1 : ℝ) : ℂ) * ((scatterContour p.2.2 : RightHalfPlane) : ℂ) ^ 2 -
      ((p.1.2.1.2 : ℝ) : ℂ) * ((scatterContour p.2.1 : RightHalfPlane) : ℂ) -
      ((p.1.2.2.2 : ℝ) : ℂ) * ((scatterContour p.2.2 : RightHalfPlane) : ℂ))) :=
    Complex.measurable_exp.comp (((((((hr.mul ((hl.pow_const 3).add
      (hm.pow_const 3))).div_const 3).sub (hξu.mul (hl.pow_const 2))).add
        (hξv.mul (hm.pow_const 2))).sub (hu.mul hl)).sub (hv.mul hm)))
  exact (((hexp.mul hB).mul hta).mul htb).div_const _

/-- The ordered heat term of eq:Q is jointly measurable in its two arguments. -/
private theorem stoppedSeries_measurable_orderedHeat {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Measurable (fun q : (Fin m × ℝ) × (Fin m × ℝ) =>
      orderedHeat ξ hξ q.1.1 q.2.1 q.1.2 q.2.2) := by
  have hpart : Measurable (fun q : (Fin m × ℝ) × (Fin m × ℝ) =>
      barrierScatterPart g r ξ q.1 q.2) :=
    Complex.continuous_re.measurable.comp
      ((stronglyMeasurable_barrierScatter_inner g r ξ).integral_prod_right'
        (ν := (volume : Measure ℝ))).measurable
  have he : (fun q : (Fin m × ℝ) × (Fin m × ℝ) => orderedHeat ξ hξ q.1.1 q.2.1 q.1.2 q.2.2) =
      fun q => barrierScatterPart g r ξ q.1 q.2 -
        Function.uncurry (barrierScatterKernel g r ξ hξ) q := by
    funext q
    simp only [Function.uncurry, barrierScatterKernel_eq_scatterPart]
    ring
  rw [he]
  exact hpart.sub (stronglyMeasurable_barrierScatterKernel g r ξ hξ).measurable

/-- The stopped kernel `Q_{R-σ}^{h_σ}` is jointly measurable in the field and its two
arguments. -/
theorem measurable_stoppedScatterKernel {m : ℕ} (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T η : ℝ) (hT : 0 < T) (hη : 0 < η) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Measurable (fun p : Field × ((Fin m × ℝ) × (Fin m × ℝ)) =>
      barrierScatterKernel (stoppedBarrier f c D T p.1) (stopRemaining f c D T η hT hη p.1)
        ξ hξ p.2.1 p.2.2) := by
  have h := (stoppedSeries_measurable_integrand f c D T η hT hη ξ).comp
    (show Measurable (fun q : ((Field × ((Fin m × ℝ) × (Fin m × ℝ))) × ℝ) × ℝ =>
      (q.1.1, q.1.2, q.2)) by fun_prop)
  have houter := (h.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).integral_prod_right' (ν := (volume : Measure ℝ))
  have hre := Complex.continuous_re.measurable.comp houter.measurable
  exact hre.sub ((stoppedSeries_measurable_orderedHeat (.inl f) ⟨1, one_pos⟩ ξ hξ).comp
    measurable_snd)

/-- The sampled minors of the stopped kernel are jointly measurable in the field and the
tuple. -/
theorem measurable_stoppedFredholmMinor {m : ℕ} (k : ℕ) (f : FiniteWedge)
    (c : Set.Ioi (0 : ℝ)) (D T η : ℝ) (hT : 0 < T) (hη : 0 < η) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) :
    Measurable (fun p : Field × (Fin k → Fin m × ℝ) =>
      fredholmMinor (barrierScatterKernel (stoppedBarrier f c D T p.1)
        (stopRemaining f c D T η hT hη p.1) ξ hξ) p.2) := by
  have hK := measurable_stoppedScatterKernel f c D T η hT hη ξ hξ
  have hz : ∀ i : Fin k, Measurable fun p : Field × (Fin k → Fin m × ℝ) => p.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hentry : ∀ i j : Fin k, Measurable fun p : Field × (Fin k → Fin m × ℝ) =>
      barrierScatterKernel (stoppedBarrier f c D T p.1) (stopRemaining f c D T η hT hη p.1)
        ξ hξ (p.2 i) (p.2 j) := by
    intro i j
    have h := hK.comp (measurable_fst.prodMk ((hz i).prodMk (hz j)))
    simp only [Function.comp_def] at h
    exact h
  unfold fredholmMinor
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun i _ => hentry _ _)

end FPPFluctuations.Landscape.Transition
