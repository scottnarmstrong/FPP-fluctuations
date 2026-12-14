module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import FPPFluctuations.Landscape.Main.Lattice.Glue.Partition
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub

/-! Match the common mass of each small continuity cell and couple the remaining mass
by a normalized product. -/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace FPPFluctuations.Landscape.Lattice

private noncomputable def balancedProduct {V : Type*} [MeasurableSpace V]
    (p q : Measure V) : Measure (V × V) :=
  (p univ)⁻¹ • p.prod q

private theorem balancedProduct_marginals {V : Type*} [MeasurableSpace V]
    (p q : Measure V) [IsFiniteMeasure p] [IsFiniteMeasure q] (hm : p univ = q univ) :
    (balancedProduct p q).map Prod.fst = p ∧ (balancedProduct p q).map Prod.snd = q := by
  by_cases hp : p univ = 0
  · have hq : q univ = 0 := hm.symm.trans hp
    rw [Measure.measure_univ_eq_zero] at hp hq
    simp [hp, hq, balancedProduct]
  · have hcoef : (p univ)⁻¹ * p univ = 1 :=
      ENNReal.inv_mul_cancel hp (measure_ne_top p _)
    constructor
    · rw [balancedProduct, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, smul_smul, ← hm,
        hcoef, one_smul]
    · rw [balancedProduct, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_smul, hcoef, one_smul]

private noncomputable def cellPart {V : Type*} [MeasurableSpace V]
    (p : Measure V) (C : Set V) (c : ℝ≥0∞) : Measure V :=
  (c / p C) • p.restrict C

private theorem cellPart_le {V : Type*} [MeasurableSpace V]
    (p : Measure V) [IsFiniteMeasure p] {C : Set V} {c : ℝ≥0∞} (hc : c ≤ p C) :
    cellPart p C c ≤ p.restrict C := by
  by_cases h : p C = 0
  · have hz : c = 0 := le_antisymm (h ▸ hc) bot_le
    rw [cellPart, hz, ENNReal.zero_div, zero_smul]
    exact bot_le
  · have hcoef : c / p C ≤ 1 :=
      (ENNReal.div_le_iff h (measure_ne_top p C)).2 (by simpa only [one_mul] using hc)
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    rw [cellPart, Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' hcoef

private theorem cellPart_mass {V : Type*} [MeasurableSpace V]
    (p : Measure V) [IsFiniteMeasure p] {C : Set V} {c : ℝ≥0∞} (hc : c ≤ p C) :
    cellPart p C c univ = c := by
  rw [cellPart, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  by_cases h : p C = 0
  · have hz : c = 0 := le_antisymm (h ▸ hc) bot_le
    simp [hz]
  · exact ENNReal.div_mul_cancel h (measure_ne_top p C)

private theorem sum_cellPart_le {V : Type*} [MeasurableSpace V] (p : Measure V)
    [IsFiniteMeasure p] (I : Finset ℕ) (C : ℕ → Set V) (c : ℕ → ℝ≥0∞)
    (hd : Pairwise (Disjoint on C)) (hC : ∀ i, MeasurableSet (C i)) (hc : ∀ i, c i ≤ p (C i)) :
    ∑ i ∈ I, cellPart p (C i) (c i) ≤ p := by
  calc
    ∑ i ∈ I, cellPart p (C i) (c i) ≤ ∑ i ∈ I, p.restrict (C i) :=
      Finset.sum_le_sum fun i _ ↦ cellPart_le p (hc i)
    _ = p.restrict (⋃ i ∈ I, C i) := by
      rw [p.restrict_biUnion_finset (fun _ _ _ _ hij ↦ hd hij) hC]
      exact (Measure.sum_coe_finset I (fun i ↦ p.restrict (C i))).symm
    _ ≤ p := Measure.restrict_le_self

private theorem balancedProduct_cell_bad_null {V : Type*} [MetricSpace V] [MeasurableSpace V]
    (p q : Measure V) [IsFiniteMeasure q] {C : Set V} {c : ℝ≥0∞}
    (hc : c ≤ q C) (hCm : MeasurableSet C) {ε : ℝ}
    (hC : ∀ ⦃x y⦄, x ∈ C → y ∈ C → dist x y ≤ ε) :
    balancedProduct (cellPart p C c) (cellPart q C c) {w | ε < dist w.1 w.2} = 0 := by
  let A := cellPart p C c
  let B := cellPart q C c
  have : IsFiniteMeasure B := isFiniteMeasure_of_le _ (cellPart_le q hc)
  have hA : A Cᶜ = 0 := by
    simp [A, cellPart, Measure.restrict_apply hCm.compl]
  have hB : B Cᶜ = 0 := by
    simp [B, cellPart, Measure.restrict_apply hCm.compl]
  have hsub : {w : V × V | ε < dist w.1 w.2} ⊆ Cᶜ ×ˢ univ ∪ univ ×ˢ Cᶜ := by
    intro w hw
    by_cases hx : w.1 ∈ C
    · exact Or.inr ⟨mem_univ _, fun hy ↦ (not_lt_of_ge (hC hx hy)) hw⟩
    · exact Or.inl ⟨hx, mem_univ _⟩
  have hz : A.prod B {w | ε < dist w.1 w.2} = 0 := by
    apply measure_mono_null hsub
    apply measure_union_null
    · rw [Measure.prod_prod, hA, zero_mul]
    · rw [Measure.prod_prod, hB, mul_zero]
  rw [balancedProduct, Measure.smul_apply, hz, smul_zero]

private theorem couple_cells {V : Type*} [MetricSpace V] [MeasurableSpace V]
    (p q : ProbabilityMeasure V) (I : Finset ℕ) (C : ℕ → Set V)
    (hd : Pairwise (Disjoint on C)) (hC : ∀ i, MeasurableSet (C i))
    {ε : ℝ} (hdiam : ∀ i ⦃x y⦄, x ∈ C i → y ∈ C i → dist x y ≤ ε)
    (hmass : 1 - ENNReal.ofReal ε ≤ ∑ i ∈ I, min (p.toMeasure (C i)) (q.toMeasure (C i))) :
    ∃ P : ProbabilityMeasure (V × V),
      P.toMeasure.map Prod.fst = p.toMeasure ∧ P.toMeasure.map Prod.snd = q.toMeasure ∧
      P.toMeasure {w | ε < dist w.1 w.2} ≤ ENNReal.ofReal ε := by
  let c i := min (p.toMeasure (C i)) (q.toMeasure (C i))
  let A i := cellPart p.toMeasure (C i) (c i)
  let B i := cellPart q.toMeasure (C i) (c i)
  have hA i : A i ≤ p.toMeasure.restrict (C i) := cellPart_le _ (min_le_left _ _)
  have hB i : B i ≤ q.toMeasure.restrict (C i) := cellPart_le _ (min_le_right _ _)
  have ha i : A i univ = c i := cellPart_mass _ (min_le_left _ _)
  have hb i : B i univ = c i := cellPart_mass _ (min_le_right _ _)
  have (i : ℕ) : IsFiniteMeasure (A i) := isFiniteMeasure_of_le _ (hA i)
  have (i : ℕ) : IsFiniteMeasure (B i) := isFiniteMeasure_of_le _ (hB i)
  let S := ∑ i ∈ I, A i
  let T := ∑ i ∈ I, B i
  have hS : S ≤ p.toMeasure := sum_cellPart_le _ I C c hd hC fun _ ↦ min_le_left _ _
  have hT : T ≤ q.toMeasure := sum_cellPart_le _ I C c hd hC fun _ ↦ min_le_right _ _
  have : IsFiniteMeasure S := isFiniteMeasure_of_le _ hS
  have : IsFiniteMeasure T := isFiniteMeasure_of_le _ hT
  let p' := p.toMeasure - S
  let q' := q.toMeasure - T
  have : IsFiniteMeasure p' := isFiniteMeasure_of_le p.toMeasure Measure.sub_le
  have : IsFiniteMeasure q' := isFiniteMeasure_of_le q.toMeasure Measure.sub_le
  have hp' : p' univ = 1 - ∑ i ∈ I, c i := by
    rw [Measure.sub_apply MeasurableSet.univ hS, measure_univ]
    simp only [S, Measure.finsetSum_apply, ha]
  have hq' : q' univ = 1 - ∑ i ∈ I, c i := by
    rw [Measure.sub_apply MeasurableSet.univ hT, measure_univ]
    simp only [T, Measure.finsetSum_apply, hb]
  let R := balancedProduct p' q'
  let D i := balancedProduct (A i) (B i)
  let P := R + ∑ i ∈ I, D i
  have hR := balancedProduct_marginals p' q' (hp'.trans hq'.symm)
  have hD i := balancedProduct_marginals (A i) (B i) ((ha i).trans (hb i).symm)
  have hfst : P.map Prod.fst = p.toMeasure := by
    change (R + ∑ i ∈ I, D i).map Prod.fst = _
    rw [Measure.map_add _ _ measurable_fst, hR.1]
    have hsum : (∑ i ∈ I, D i).map Prod.fst = ∑ i ∈ I, A i := by
      rw [← Measure.mapₗ_apply_of_measurable measurable_fst, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (Measure.mapₗ_apply_of_measurable measurable_fst _).trans (hD i).1
    rw [hsum]
    exact Measure.sub_add_cancel_of_le hS
  have hsnd : P.map Prod.snd = q.toMeasure := by
    change (R + ∑ i ∈ I, D i).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd, hR.2]
    have hsum : (∑ i ∈ I, D i).map Prod.snd = ∑ i ∈ I, B i := by
      rw [← Measure.mapₗ_apply_of_measurable measurable_snd, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (Measure.mapₗ_apply_of_measurable measurable_snd _).trans (hD i).2
    rw [hsum]
    exact Measure.sub_add_cancel_of_le hT
  have hP : IsProbabilityMeasure P := by
    constructor
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
      using congrArg (fun m : Measure V ↦ m univ) hfst
  refine ⟨⟨P, hP⟩, hfst, hsnd, ?_⟩
  change (R + ∑ i ∈ I, D i) _ ≤ _
  rw [Measure.add_apply, Measure.finsetSum_apply]
  have hnull i : D i {w | ε < dist w.1 w.2} = 0 :=
    balancedProduct_cell_bad_null _ _ (min_le_right _ _) (hC i) (hdiam i)
  simp only [hnull, Finset.sum_const_zero, add_zero]
  have hRu : R univ = p' univ := by
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      using congrArg (fun m : Measure V ↦ m univ) hR.1
  refine (measure_mono (subset_univ _)).trans ?_
  rw [hRu, hp']
  exact (tsub_le_iff_right.mpr (by simpa only [add_comm] using tsub_le_iff_right.mp hmass))

/-- Weak convergence gives couplings whose two vectors are close off a small event. -/
theorem km4_eventually_couple_vectors {V ι : Type*} [MetricSpace V] [SecondCountableTopology V]
    [Nonempty V] [MeasurableSpace V] [BorelSpace V] {l : Filter ι}
    (p : ProbabilityMeasure V) (q : ι → ProbabilityMeasure V)
    (h : Tendsto q l (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ P : ProbabilityMeasure (V × V),
      P.toMeasure.map Prod.fst = p.toMeasure ∧ P.toMeasure.map Prod.snd = (q i).toMeasure ∧
      P.toMeasure {w | ε < dist w.1 w.2} ≤ ENNReal.ofReal ε := by
  have hcut : (1 : ℝ≥0∞) - ENNReal.ofReal ε < 1 :=
    ENNReal.sub_lt_self (by simp) (by simp) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨I, C, hd, hC, hnull, hdiam, hmass⟩ := km4_exists_small_continuity_cells p hε hcut
  have hsum : Tendsto (fun j ↦ ∑ i ∈ I, min (p.toMeasure (C i)) ((q j).toMeasure (C i)))
      l (𝓝 (p.toMeasure (⋃ i ∈ I, C i))) := by
    rw [measure_biUnion_finset (fun _ _ _ _ hij ↦ hd hij) fun i _ ↦ hC i]
    exact tendsto_finsetSum _ fun i _ ↦ by
      simpa only [min_self] using (tendsto_const_nhds (x := p.toMeasure (C i))).min
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (hnull i))
  filter_upwards [hsum.eventually (Ioi_mem_nhds hmass)] with j hj
  exact couple_cells p (q j) I C hd hC hdiam (le_of_lt hj)

end FPPFluctuations.Landscape.Lattice
