module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Disjointed

/-! Continuity cells of small diameter covering all but a prescribed mass. -/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace FPPFluctuations.Landscape.Lattice

private theorem null_frontier_disjointed {V : Type*} [TopologicalSpace V]
    [MeasurableSpace V] (μ : Measure V) (B : ℕ → Set V)
    (hB : ∀ i, μ (frontier (B i)) = 0) (i : ℕ) :
    μ (frontier (disjointed B i)) = 0 := by
  let U := (Finset.Iio i : Finset ℕ)
  have hU : μ (frontier (⋃ j ∈ U, B j)) = 0 :=
    measure_mono_null (U.frontier_biUnion_subset B)
      ((measure_biUnion_null_iff U.finite_toSet.countable).2 fun j _ ↦ hB j)
  rw [disjointed_apply, Finset.sup_set_eq_biUnion, Set.sdiff_eq]
  have hsub := frontier_inter_subset (B i) (⋃ j ∈ U, B j)ᶜ
  rw [frontier_compl] at hsub
  exact measure_mono_null (hsub.trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null (hB i) hU)

/-- Disjoint continuity cells of diameter at most `ε`, with union of mass greater than `a`.
The complement serves as the tail cell. -/
theorem km4_exists_small_continuity_cells {V : Type*} [MetricSpace V] [SecondCountableTopology V]
    [Nonempty V] [MeasurableSpace V] [BorelSpace V] (μ : ProbabilityMeasure V)
    {ε : ℝ} (hε : 0 < ε) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ (I : Finset ℕ) (C : ℕ → Set V),
      Pairwise (Disjoint on C) ∧ (∀ i, MeasurableSet (C i)) ∧
      (∀ i, (μ : Measure V) (frontier (C i)) = 0) ∧
      (∀ i ⦃x y⦄, x ∈ C i → y ∈ C i → dist x y ≤ ε) ∧
      a < (μ : Measure V) (⋃ i ∈ I, C i) := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq V
  have hex (i : ℕ) : ∃ r ∈ Ioo (ε / 4) (ε / 2),
      (μ : Measure V) (frontier (Metric.ball (u i) r)) = 0 := by
    simpa only [Metric.thickening_singleton] using
      exists_null_frontier_thickening (μ : Measure V) {u i} (by linarith : ε / 4 < ε / 2)
  choose r hr hnull using hex
  let B (i : ℕ) := Metric.ball (u i) (r i)
  have hcover : ⋃ i, B i = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu x (ε / 4) (by positivity)
    exact mem_iUnion.mpr ⟨i, hi.trans (hr i).1⟩
  let C := disjointed B
  have hcoverC : ⋃ i, C i = univ := iUnion_disjointed.trans hcover
  have hlim : Tendsto (fun n ↦ (μ : Measure V) (accumulate C n)) atTop (𝓝 1) := by
    simpa only [hcoverC, measure_univ] using
      (tendsto_measure_iUnion_accumulate (μ := (μ : Measure V)) (s := C))
  obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds ha)).exists
  refine ⟨Finset.Iic n, C, disjoint_disjointed B, ?_, null_frontier_disjointed _ _ hnull,
    ?_, ?_⟩
  · intro i
    change MeasurableSet (disjointed B i)
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact Metric.isOpen_ball.measurableSet.diff (Finset.measurableSet_biUnion _ fun _ _ ↦
      Metric.isOpen_ball.measurableSet)
  · intro i x y hx hy
    have hx' := Metric.mem_ball.mp (disjointed_subset B i hx)
    have hy' := Metric.mem_ball.mp (disjointed_subset B i hy)
    calc
      dist x y ≤ dist x (u i) + dist y (u i) := dist_triangle_right _ _ _
      _ ≤ ε := by linarith [(hr i).2]
  · simpa only [accumulate_def, Finset.mem_Iic] using hn

end FPPFluctuations.Landscape.Lattice
