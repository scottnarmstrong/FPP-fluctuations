module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Transition.Stopped.Barrier
public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
import FPPFluctuations.Landscape.Main.Transition.Series.Admissible
import FPPFluctuations.Landscape.Main.Transition.Stopped.SeriesMinor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The expected stopped Fredholm series

`E[Φ_{R-σ}(h_σ)] = Φ_R(f)` (landscape.tex §6.3, lines 726–732). Each expected sampled minor of
the stopped kernel is the corresponding minor of `Q_R^f`. Since every stopped barrier lies below
the parabola and `R - σ ∈ [η, R]`, the uniform majorant of the series eq:Fred dominates every
term uniformly in the field; this justifies exchanging the expectation with the threshold
integrals (Fubini) and with the summation (dominated convergence).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem stoppedSeries_below (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T : ℝ) (hD : barrier_below_parabola (.inl f) D c) (K : Field) :
    barrier_below_parabola (stoppedBarrier f c D T K) D c := by
  by_cases ht : 0 < parabolaStop K f c D T
  · rw [stoppedBarrier_of_pos ht]
    exact fun x => parabolaStop_below_parabola K f c D T ht x
  · rw [stoppedBarrier_of_not_pos ht]
    exact hD

private theorem stoppedSeries_remaining_mem (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T η : ℝ) (hT : 0 < T) (hη : 0 < η) (K : Field) :
    ((stopRemaining f c D T η hT hη K : ℝ)) ∈ Icc η (T + η) :=
  ⟨le_stopRemaining f c D T η hT hη K, by
    rw [stopRemaining_coe]
    linarith [(parabolaStop_mem_Icc K f c D T hT).1]⟩

/-- The expected stopped Fredholm series is MQR's transition CDF at time `R = T + η`:
`E[Φ_{R-σ}(h_σ)] = Φ_R(f)` (landscape.tex §6.3, lines 726–732). -/
theorem integral_stopped_barrierCdf {m : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T η : ℝ) (hT : 0 < T) (hη : 0 < η)
    (hD : barrier_below_parabola (.inl f) D c) (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (b : Fin m → ℝ) :
    Integrable (fun K => barrierCdf (stoppedBarrier f c D T K)
      (stopRemaining f c D T η hT hη K) ξ hξ b) (μ : Measure Field) ∧
    ∫ K, barrierCdf (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ b
      ∂(μ : Measure Field) = mqrCdf f ⟨T + η, add_pos hT hη⟩ ξ hξ b := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let : ∀ k, SigmaFinite (fredholmMinorMeasure b k) := fun k =>
    inferInstanceAs (SigmaFinite (Measure.pi fun _ : Fin k => fredholmMeasure b))
  obtain ⟨Q, hQ⟩ : ∃ Q : Field → (Fin m × ℝ) → (Fin m × ℝ) → ℝ, ∀ K, Q K =
      barrierScatterKernel (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ :=
    ⟨_, fun _ => rfl⟩
  let I : ℕ → Field → ℝ := fun k K => ∫ z, fredholmMinor (Q K) z ∂fredholmMinorMeasure b k
  let F : ℕ → Field → ℝ := fun k K => (-1 : ℝ) ^ k / (k.factorial : ℝ) * I k K
  obtain ⟨S, hS, -, hSle⟩ := exists_barrierCdf_series_majorant D c η (T + η) c.2 hη ξ hξ b
  have hmaj : ∀ k K, (k.factorial : ℝ)⁻¹ *
      ∫ z, |fredholmMinor (Q K) z| ∂fredholmMinorMeasure b k ≤ S k := fun k K => by
    rw [hQ]
    exact hSle _ (stoppedSeries_below f c D T hD K) _
      (stoppedSeries_remaining_mem f c D T η hT hη K) k
  have hjm : ∀ k, Measurable (Function.uncurry fun K (z : Fin k → Fin m × ℝ) =>
      fredholmMinor (Q K) z) := fun k => by
    have h := measurable_stoppedFredholmMinor k f c D T η hT hη ξ hξ
    simp only [← hQ] at h
    exact h
  have hIm : ∀ k, Measurable (I k) := fun k =>
    ((hjm k).stronglyMeasurable.integral_prod_right' (ν := fredholmMinorMeasure b k)).measurable
  have hFm : ∀ k, Measurable (F k) := fun k => (hIm k).const_mul _
  -- the terms are dominated by the majorant, uniformly in the field
  have hFb : ∀ k K, ‖F k K‖ ≤ S k := by
    intro k K
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    refine le_trans ?_ (hmaj k K)
    simp only [F, I, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_natCast, one_div]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.2 hk.le)
  -- Fubini for each order
  have hFub : ∀ k, ∫ K, I k K ∂(μ : Measure Field) =
      ∫ z, fredholmMinor (barrierScatterKernel (.inl f) ⟨T + η, add_pos hT hη⟩ ξ hξ) z
        ∂fredholmMinorMeasure b k := by
    intro k
    have hint : Integrable (Function.uncurry fun K (z : Fin k → Fin m × ℝ) =>
        fredholmMinor (Q K) z) ((μ : Measure Field).prod (fredholmMinorMeasure b k)) := by
      rw [integrable_prod_iff (hjm k).aestronglyMeasurable]
      refine ⟨ae_of_all _ fun K => ?_, ?_⟩
      · simp only [Function.uncurry_apply_pair]
        rw [hQ]
        exact integrable_fredholmMinor_barrierScatterKernel _ _ ξ hξ b k
      refine Integrable.of_bound
        ((hjm k).norm.stronglyMeasurable.integral_prod_right'
          (ν := fredholmMinorMeasure b k)).aestronglyMeasurable
        ((k.factorial : ℝ) * S k) (ae_of_all _ fun K => ?_)
      have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      have h := hmaj k K
      rw [inv_mul_le_iff₀ hk] at h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using h
    simp only [I]
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hQ]
    exact (integral_stopped_fredholmMinor μ hμ f c D T η hT hη hD ξ hξ z).2
  -- the series converges for every field
  have hcdf : ∀ K, barrierCdf (stoppedBarrier f c D T K) (stopRemaining f c D T η hT hη K) ξ hξ b =
      ∑' k, F k K := fun K => by
    simp only [F, I, hQ]
    rfl
  have hsum : ∀ K, HasSum (fun k => F k K) (∑' k, F k K) :=
    fun K => (Summable.of_norm_bounded hS fun k => hFb k K).hasSum
  simp only [hcdf]
  refine ⟨Integrable.of_bound ?_ (∑' k, S k) (ae_of_all _ fun K =>
    (hsum K).norm_le_of_bounded hS.hasSum fun k => hFb k K), ?_⟩
  · exact (measurable_of_tendsto_metrizable
      (fun n => Finset.measurable_sum (Finset.range n) fun k _ => hFm k)
      (tendsto_pi_nhds.2 fun K => (hsum K).tendsto_sum_nat)).aestronglyMeasurable
  have hlim := hasSum_integral_of_dominated_convergence (μ := (μ : Measure Field))
    (fun k _ => S k) (fun k => (hFm k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun K => hFb k K) (ae_of_all _ fun _ => hS) (integrable_const _)
    (ae_of_all _ hsum)
  rw [← hlim.tsum_eq, ← barrierCdf_inl]
  refine tsum_congr fun k => ?_
  simp only [F]
  rw [integral_const_mul, hFub k]

end FPPFluctuations.Landscape.Transition
