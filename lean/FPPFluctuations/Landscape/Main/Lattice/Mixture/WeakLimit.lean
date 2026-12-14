module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import FPPFluctuations.Landscape.Main.Lattice.Mixture.UniformTests

/-! Weak convergence for the finite mixtures in Corollary BM (ls:881, 889)
and the independent choice of length in the current calculation (ls:990, 1038). -/

public section

open MeasureTheory Filter
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

private theorem km4_finite_mixture_test_bound {X I : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype I] (g : X →ᵇ ℝ)
    (μ : I → ProbabilityMeasure X) (mix : ProbabilityMeasure X) (q : I → ℝ≥0∞)
    (hq : ∑ i, q i = 1) (hmix : (mix : Measure X) = ∑ i, q i • (μ i : Measure X))
    {c δ : ℝ} (hδ : ∀ i, |(∫ x, g x ∂(μ i : Measure X)) - c| ≤ δ) :
    |(∫ x, g x ∂(mix : Measure X)) - c| ≤ δ := by
  have hfinite (i : I) : q i ≠ ∞ := by
    intro hi
    have htop : ∑ j, q j = ∞ := ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, hi⟩
    rw [hq] at htop
    exact ENNReal.one_ne_top htop
  have hmass : ∑ i, (q i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => hfinite i), hq, ENNReal.toReal_one]
  have hweighted :
      (∫ x, g x ∂(mix : Measure X)) =
        ∑ i, (q i).toReal * (∫ x, g x ∂(μ i : Measure X)) := by
    rw [hmix, integral_finsetSum_measure
      (fun i _ => (g.integrable (μ i : Measure X)).smul_measure (hfinite i))]
    simp only [integral_smul_measure, smul_eq_mul]
  have hcentered :
      (∫ x, g x ∂(mix : Measure X)) - c =
        ∑ i, (q i).toReal * ((∫ x, g x ∂(μ i : Measure X)) - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul, hweighted]
  rw [hcentered]
  calc
    _ ≤ ∑ i, |(q i).toReal * ((∫ x, g x ∂(μ i : Measure X)) - c)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (q i).toReal * δ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hδ i) ENNReal.toReal_nonneg
    _ = δ := by rw [← Finset.sum_mul, hmass, one_mul]

/-- Weak limits are stable under arbitrary finite probability mixtures of uniformly
convergent component laws. -/
theorem km4_tendsto_finite_mixtures {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ι : ℕ+ → Type*) [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (μ : (n : ℕ+) → ι n → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (q : (n : ℕ+) → ι n → ℝ≥0∞) (mix : ℕ+ → ProbabilityMeasure X)
    (_hq : ∀ n, ∑ i, q n i = 1)
    (_hmix : ∀ n, (mix n : Measure X) = ∑ i, q n i • (μ n i : Measure X))
    (_h : ∀ f : (n : ℕ+) → ι n, Tendsto (fun n => μ n (f n)) atTop (𝓝 ν)) :
    Tendsto mix atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let c := ∫ x, g x ∂(ν : Measure X)
  let v (n : ℕ+) (i : ι n) := ∫ x, g x ∂(μ n i : Measure X)
  have hv (f : (n : ℕ+) → ι n) : Tendsto (fun n => v n (f n)) atTop (𝓝 c) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (_h f) g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [km4_eventually_uniform_test atTop ι v c hv (half_pos hε)] with n hn
  rw [Real.dist_eq]
  exact (km4_finite_mixture_test_bound g (μ n) (mix n) (q n) (_hq n) (_hmix n)
    (fun i => (hn i).le)).trans_lt (half_lt_self hε)

end FPPFluctuations.Landscape.Lattice
