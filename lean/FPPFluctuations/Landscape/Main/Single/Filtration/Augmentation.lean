module

public import FPPFluctuations.Landscape.Main.Single.Filtration.Defs

/-! Adjoining ambient null sets preserves independence of adjacent slabs. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem augmented_representative (μ : FieldLaw) (u : ℝ≥0) {A : Set Field}
    (hA : MeasurableSet[singleAugmentedSlab μ u] A) :
    ∃ B, MeasurableSet[MeasurableSpace.comap (restrictSlab 0 u) inferInstance] B ∧
      A =ᵐ[(μ : Measure Field)] B := by
  let ν : Measure Field := μ
  let raw := MeasurableSpace.comap (restrictSlab 0 u) inferInstance
  change MeasurableSet[raw ⊔ MeasurableSpace.generateFrom {S | ν S = 0}] A at hA
  rw [← @MeasurableSpace.generateFrom_measurableSet Field raw,
    MeasurableSpace.generateFrom_sup_generateFrom] at hA
  induction hA with
  | basic S hS =>
      rcases hS with hS | hS
      · exact ⟨S, hS, .rfl⟩
      · exact ⟨∅, .empty, ae_eq_empty.mpr hS⟩
  | empty => exact ⟨∅, .empty, .rfl⟩
  | compl S _ ih =>
      obtain ⟨T, hT, hST⟩ := ih
      exact ⟨Tᶜ, hT.compl, ae_eq_set_compl_compl.mpr hST⟩
  | iUnion S _ ih =>
      choose T hT hST using ih
      exact ⟨⋃ n, T n, .iUnion hT, EventuallyEqSet.countable_iUnion hST⟩

private theorem raw_adjacent_indep (μ : FieldLaw) (hμ : slab_independent μ)
    (u : ℝ≥0) (t : ℝ) (hut : (u : ℝ) < t) :
    Indep (MeasurableSpace.comap (restrictSlab 0 u) inferInstance)
      (MeasurableSpace.comap (restrictSlab u t) inferInstance) (μ : Measure Field) := by
  by_cases hu : 0 < (u : ℝ)
  · let a : Fin 2 → ℝ := ![0, u]
    let b : Fin 2 → ℝ := ![u, t]
    have hab : ∀ i, a i < b i := by
      intro i
      fin_cases i
      · exact hu
      · exact hut
    have hdis : Disjoint (Ioo (0 : ℝ) u) (Ioo (u : ℝ) t) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₂.1.le) h₁.2
    have hd : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hij rfl).elim
    exact (hμ 2 a b hab hd).indepFun (i := 0) (j := 1) (by decide)
  · have hu₀ : (u : ℝ) = 0 := le_antisymm (le_of_not_gt hu) u.coe_nonneg
    have : IsEmpty (SlabPoints 0 u) :=
      ⟨fun z => (not_lt_of_ge (z.property.2.trans (hu₀.le.trans z.property.1))) z.val.property⟩
    have hbot : MeasurableSpace.comap (restrictSlab 0 u) inferInstance = ⊥ := by
      apply le_antisymm _ bot_le
      have hconst : restrictSlab 0 u = fun _ => restrictSlab 0 u 0 :=
        funext fun _ => ContinuousMap.ext fun z => isEmptyElim z
      rw [hconst, MeasurableSpace.comap_const]
    rw [hbot]
    exact indep_bot_left _

/-- On the completed field space the augmented past and the next slab are independent. -/
theorem single_augmentedSlab_indep_next (μ : FieldLaw) (hμ : slab_independent μ)
    (u t : ℝ≥0) (hut : u < t) :
    Indep (singleAugmentedSlab μ u)
      (MeasurableSpace.comap (restrictSlab u t) inferInstance) (μ : Measure Field).completion := by
  apply (Indep_iff _ _ _).mpr
  intro A B hA hB
  obtain ⟨A₀, hA₀, hEq⟩ := augmented_representative μ u hA
  have hEq' : A =ᵐ[(μ : Measure Field).completion] A₀ := by
    rwa [Measure.ae_completion]
  calc
    (μ : Measure Field).completion (A ∩ B) =
        (μ : Measure Field).completion (A₀ ∩ B) :=
      measure_congr (hEq'.inter .rfl)
    _ = (μ : Measure Field).completion A₀ * (μ : Measure Field).completion B := by
      change (μ : Measure Field) (A₀ ∩ B) = (μ : Measure Field) A₀ * (μ : Measure Field) B
      exact
        (Indep_iff _ _ _).mp (raw_adjacent_indep μ hμ u t hut) A₀ B hA₀ hB
    _ = (μ : Measure Field).completion A * (μ : Measure Field).completion B := by
      rw [measure_congr hEq']

end FPPFluctuations.Landscape.Single
