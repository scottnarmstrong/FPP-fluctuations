module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionLocal
import FPPFluctuations.Landscape.Main.Single.Diagonal.Separated

/-! Independent approximants from disjoint label collections and the finite-list estimate. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem measure_finset_diagonal_approximants
    {Ω : Type*} [MeasurableSpace Ω] {k N : ℕ} (Q : Measure Ω)
    [IsProbabilityMeasure Q] (W : Fin N → Ω → ℝ)
    (hW : ∀ i, Measurable (W i)) (hi : iIndepFun W Q)
    (L : Fin k → Finset (Fin N))
    (hL : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (F : ∀ j, (L j → ℝ) → ℝ) (hF : ∀ j, Measurable (F j)) (b : ℝ) :
    ∀ J : Finset (Fin k),
      Q {w | ∀ j ∈ J, F j (fun i => W i w) < b} =
        ∏ j ∈ J, Q {w | F j (fun i => W i w) < b} := by
  classical
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    let U := J.biUnion L
    have hU : Disjoint (L j) U := by
      refine Finset.disjoint_left.mpr fun i hij hiU => ?_
      obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp hiU
      exact Finset.disjoint_left.mp (hL j l (ne_of_mem_of_not_mem hl hj).symm) hij hil
    let liftIndex (l : J) (i : L l) : U :=
      ⟨i.val, Finset.mem_biUnion.mpr ⟨l.val, l.property, i.property⟩⟩
    let A : Set (L j → ℝ) := {w | F j w < b}
    let D : Set (U → ℝ) := ⋂ l : J, {w | F l (fun i => w (liftIndex l i)) < b}
    have hA : MeasurableSet A := (hF j) measurableSet_Iio
    have hD : MeasurableSet D := MeasurableSet.iInter fun l =>
      ((hF l).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (liftIndex l i)))
        measurableSet_Iio
    let P (w : Ω) (i : L j) := W i w
    let T (w : Ω) (i : U) := W i w
    have hP : P ⁻¹' A = {w | F j (fun i => W i w) < b} := rfl
    have hT : T ⁻¹' D = {w | ∀ l ∈ J, F l (fun i => W i w) < b} := by
      ext w
      simp only [mem_preimage, D, mem_iInter, mem_ofPred_eq, T, liftIndex]
      exact ⟨fun h l hl => h ⟨l, hl⟩, fun h l => h l l.property⟩
    have hins : {w | ∀ l ∈ insert j J, F l (fun i => W i w) < b} =
        P ⁻¹' A ∩ T ⁻¹' D := by
      rw [hP, hT]
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, Finset.forall_mem_insert]
    rw [hins, (hi.indepFun_finset (L j) U hU hW).measure_inter_preimage_eq_mul A D hA hD,
      hP, hT, ih, Finset.prod_insert hj]

private theorem measurable_single_diagonal_eval (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Measurable (fun K : Field => fieldAt K 0 t ht x x) :=
  ContinuousMap.measurable_eval (⟨(x, 0, x, t), ht⟩ : R4up)

/-- Use one list coupling for the joint estimate and all of the one-strip comparisons. -/
theorem measure_single_diagonal_coupling (μ : FieldLaw) (t : ℝ) (ht : 0 < t)
    (B R δ ε : ℝ) (hεsmall : ε ≤ 1 / 8) (hδ : δ ≤ 1 / 8)
    (hB : ∀ x : ℝ, (μ : Measure Field) {K | fieldAt K 0 t ht x x < -B}
      ≤ ENNReal.ofReal (1 / 8))
    {k N : ℕ} (g : Fin k → ℝ) (z : Fin N → ℝ)
    (hsep : ∀ i j, i ≠ j → 2 * R < |g i - g j|)
    (Q : ProbabilityMeasure (Field × (Fin N → ℝ)))
    (F : ∀ j : Fin k, (LocalIndices z (g j) R → ℝ) → ℝ)
    (hmap : (Q : Measure (Field × (Fin N → ℝ))).map Prod.fst = (μ : Measure Field))
    (hi : iIndepFun (fun i (w : Field × (Fin N → ℝ)) => w.2 i)
      (Q : Measure (Field × (Fin N → ℝ))))
    (hF : ∀ j, Measurable (F j))
    (hupper : (Q : Measure (Field × (Fin N → ℝ)))
      {w | ∃ j, fieldAt w.1 0 t ht (g j) (g j) + ε < F j (fun i => w.2 i)}
        ≤ ENNReal.ofReal ε)
    (hlower : ∀ a : ℝ, (Q : Measure (Field × (Fin N → ℝ)))
      {w | ∃ j, g j ∈ Icc a (a + t ^ ((2 : ℝ) / 3)) ∧
        F j (fun i => w.2 i) + ε < fieldAt w.1 0 t ht (g j) (g j)}
        ≤ ENNReal.ofReal (δ + ε))
    (E : Set Field) (hE : MeasurableSet E)
    (hsub : ∀ K ∈ E, ∀ j, fieldAt K 0 t ht (g j) (g j) < -(B + 2)) :
    (μ : Measure Field) E ≤ (ENNReal.ofReal (1 / 2)) ^ k + ENNReal.ofReal ε := by
  classical
  let ν : Measure (Field × (Fin N → ℝ)) := Q
  let S (w : Field × (Fin N → ℝ)) (j : Fin k) := F j (fun i => w.2 i)
  let A (j : Fin k) : Set (Field × (Fin N → ℝ)) := {w | S w j < -(B + 2) + 1}
  have hsingle (j : Fin k) : ν (A j) ≤ ENNReal.ofReal (1 / 2) := by
    let M : Set Field := {K | fieldAt K 0 t ht (g j) (g j) < -B}
    let D : Set (Field × (Fin N → ℝ)) :=
      {w | ∃ l, g l ∈ Icc (g j) (g j + t ^ ((2 : ℝ) / 3)) ∧
        S w l + ε < fieldAt w.1 0 t ht (g l) (g l)}
    have hM : MeasurableSet M := (measurable_single_diagonal_eval t ht (g j)) measurableSet_Iio
    have hMj : ν (Prod.fst ⁻¹' M) ≤ ENNReal.ofReal (1 / 8) := by
      rw [← Measure.map_apply measurable_fst hM, hmap]
      exact hB (g j)
    calc
      ν (A j) ≤ ν (Prod.fst ⁻¹' M ∪ D) := by
        apply measure_mono
        intro w hw
        by_cases h : S w j + ε < fieldAt w.1 0 t ht (g j) (g j)
        · exact Or.inr ⟨j, ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)⟩, h⟩
        · apply Or.inl
          change fieldAt w.1 0 t ht (g j) (g j) < -B
          change S w j < -(B + 2) + 1 at hw
          linarith only [le_of_not_gt h, hw, hεsmall]
      _ ≤ ν (Prod.fst ⁻¹' M) + ν D := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (δ + ε) :=
        add_le_add hMj (hlower (g j))
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 4) :=
        add_le_add_right (ENNReal.ofReal_le_ofReal (by linarith only [hδ, hεsmall])) _
      _ ≤ ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  let L (j : Fin k) := Finset.univ.filter fun i : Fin N => |z i - g j| ≤ R
  let F' (j : Fin k) (w : L j → ℝ) :=
    F j (fun i => w ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩)
  have hF' (j : Fin k) : Measurable (F' j) :=
    (hF j).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hL (i j : Fin k) (hij : i ≠ j) : Disjoint (L i) (L j) :=
    Finset.disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp (single_diagonal_labels_disjoint z (hsep i j hij))
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hprod : ν {w | ∀ j, S w j < -(B + 2) + 1} = ∏ j, ν (A j) := by
    simpa only [Finset.mem_univ, forall_const, F', S, A] using
      measure_finset_diagonal_approximants ν (fun i w => w.2 i)
        (fun i => (measurable_pi_apply i).comp measurable_snd) hi L hL F' hF' (-(B + 2) + 1)
        Finset.univ
  let U : Set (Field × (Fin N → ℝ)) :=
    {w | ∃ j, fieldAt w.1 0 t ht (g j) (g j) + ε < S w j}
  rw [← hmap, Measure.map_apply measurable_fst hE]
  calc
    ν (Prod.fst ⁻¹' E) ≤ ν ({w | ∀ j, S w j < -(B + 2) + 1} ∪ U) := by
      apply measure_mono
      intro w hw
      by_cases h : w ∈ U
      · exact Or.inr h
      · apply Or.inl
        intro j
        have hle : S w j ≤ fieldAt w.1 0 t ht (g j) (g j) + ε :=
          le_of_not_gt fun hj => h ⟨j, hj⟩
        linarith only [hle, hsub w.1 hw j, hεsmall]
    _ ≤ ν {w | ∀ j, S w j < -(B + 2) + 1} + ν U := measure_union_le _ _
    _ ≤ _ := by
      rw [hprod]
      refine add_le_add ?_ hupper
      calc
        _ ≤ ∏ _j : Fin k, ENNReal.ofReal (1 / 2) := Finset.prod_le_prod fun j _ => hsingle j
        _ = _ := by simp

end FPPFluctuations.Landscape.Single

end
