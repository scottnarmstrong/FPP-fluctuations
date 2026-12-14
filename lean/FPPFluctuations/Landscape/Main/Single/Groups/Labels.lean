module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion

/-! Finite-list label couplings and the error from the one-sided comparisons in ls:202–212. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The label and field carrier of a finite-list coupling. -/
abbrev SingleLabelField (N : ℕ) := Field × (Fin N → ℝ)

/-- The simultaneous label error on the finite list. -/
def singleLabelError {ι : Type*} {N : ℕ} (t : ℝ) (ht : 0 < t)
    (x y : ι → ℝ) (S : SingleLabelField N → ι → ℝ) (ε : ℝ) :
    Set (SingleLabelField N) :=
  {w | ∃ j, ε < |S w j - fieldAt w.1 0 t ht (x j) (y j)|}

theorem measurableSet_singleLabelError {ι : Type*} [Finite ι] {N : ℕ} (t : ℝ)
    (ht : 0 < t) (x y : ι → ℝ) (S : SingleLabelField N → ι → ℝ)
    (hS : ∀ j, Measurable (fun w => S w j)) (ε : ℝ) :
    MeasurableSet (singleLabelError t ht x y S ε) := by
  rw [show singleLabelError t ht x y S ε =
    ⋃ j : ι, {w | ε < |S w j - fieldAt w.1 0 t ht (x j) (y j)|} by
      ext w
      simp only [singleLabelError, mem_ofPred_eq, mem_iUnion]]
  refine MeasurableSet.iUnion fun j => ?_
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hS j).sub
    ((ContinuousMap.measurable_eval (⟨(x j, 0, y j, t), ht⟩ : R4up)).comp
      measurable_fst)))

private theorem single_label_error_measure {ι σ : Type*} [Fintype σ] {N : ℕ}
    (ν : Measure (SingleLabelField N)) (t : ℝ) (ht : 0 < t) (x y : ι → ℝ)
    (a : σ → ℝ) (ha : ∀ j, ∃ i, x j = a i)
    (S : SingleLabelField N → ι → ℝ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hu : ν {w | ∃ j, fieldAt w.1 0 t ht (x j) (y j) + ε < S w j} ≤ ENNReal.ofReal ε)
    (hl : ∀ b : ℝ, ν {w | ∃ j, x j ∈ Icc b (b + t ^ ((2 : ℝ) / 3)) ∧
        S w j + ε < fieldAt w.1 0 t ht (x j) (y j)} ≤ ENNReal.ofReal (δ + ε)) :
    ν (singleLabelError t ht x y S ε) ≤ ENNReal.ofReal (ε + Fintype.card σ * (δ + ε)) := by
  classical
  let starts := Finset.univ.image a
  let U : Set (SingleLabelField N) :=
    {w | ∃ j, fieldAt w.1 0 t ht (x j) (y j) + ε < S w j}
  let L (b : ℝ) : Set (SingleLabelField N) :=
    {w | ∃ j, x j ∈ Icc b (b + t ^ ((2 : ℝ) / 3)) ∧
      S w j + ε < fieldAt w.1 0 t ht (x j) (y j)}
  have hsub : singleLabelError t ht x y S ε ⊆ U ∪ ⋃ b ∈ starts, L b := by
    rintro w ⟨j, hj⟩
    rcases lt_abs.mp hj with h | h
    · exact Or.inl ⟨j, by linarith only [h]⟩
    · obtain ⟨i, hi⟩ := ha j
      refine Or.inr (mem_iUnion.mpr ⟨a i, mem_iUnion.mpr
        ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), j, ?_, by linarith only [h]⟩⟩)
      rw [hi]
      exact ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)⟩
  have hcard : starts.card ≤ Fintype.card σ :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hsum : (∑ b ∈ starts, ν (L b)) ≤ ENNReal.ofReal (Fintype.card σ * (δ + ε)) := by
    calc
      _ ≤ ∑ _b ∈ starts, ENNReal.ofReal (δ + ε) := Finset.sum_le_sum fun b _ => hl b
      _ = ENNReal.ofReal (starts.card * (δ + ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hcard) (add_nonneg hδ hε))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hu ((measure_biUnion_finset_le starts L).trans hsum)).trans_eq
      (ENNReal.ofReal_add hε (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hδ hε))).symm))

/-- The label coordinates used by a group are contained in this finite spatial window. -/
noncomputable def singleGroupLabels {N : ℕ} (z : Fin N → ℝ) (l r : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i => z i ∈ Icc l r

theorem mem_singleGroupLabels {N : ℕ} (z : Fin N → ℝ) (l r : ℝ) (i : Fin N) :
    i ∈ singleGroupLabels z l r ↔ z i ∈ Icc l r := by
  classical
  simp [singleGroupLabels]

theorem single_group_labels_disjoint {N : ℕ} (z : Fin N → ℝ)
    {l₁ r₁ l₂ r₂ : ℝ} (hgap : r₁ < l₂) :
    Disjoint (singleGroupLabels z l₁ r₁) (singleGroupLabels z l₂ r₂) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact (not_le_of_gt hgap) (((mem_singleGroupLabels _ _ _ _).mp hj).1.trans
    ((mem_singleGroupLabels _ _ _ _).mp hi).2)

/-- The local criterion applies on an arbitrary finite list. The lower comparison costs
one term per start in the supplied finite family. -/
theorem exists_single_group_label_coupling (μ : FieldLaw) (hμ : continuum_criterion μ) :
    ∃ (C : ℝ) (Cp : ℝ → ℝ), 0 < C ∧ (∀ p > 0, 0 < Cp p) ∧
    ∀ {ι σ : Type*} [Fintype ι] [Fintype σ], ∀ (x y : ι → ℝ)
    (a : σ → ℝ), (∀ j, ∃ i, x j = a i) →
    ∀ (t : ℝ) (ht : 0 < t) (ρ : ℝ), 1 ≤ ρ → ∀ r : ℝ,
      ρ * t ^ ((2 : ℝ) / 3) = r → (∀ j, |x j - y j| ≤ r) →
    ∀ ε p : ℝ, 0 < ε → 0 < p →
    ∃ (N : ℕ) (z : Fin N → ℝ) (Q : ProbabilityMeasure (SingleLabelField N))
      (F : ∀ j : ι, (LocalIndices z (x j) (C * r) → ℝ) → ℝ),
      (Q : Measure (SingleLabelField N)).map Prod.fst = (μ : Measure Field) ∧
      iIndepFun (fun i w => w.2 i) (Q : Measure (SingleLabelField N)) ∧
      (∀ j, Measurable (F j)) ∧
      (Q : Measure (SingleLabelField N))
        (singleLabelError t ht x y (fun w j => F j (fun i => w.2 i)) ε) ≤
          ENNReal.ofReal (ε + Fintype.card σ * (Cp p * ρ ^ (-p) + ε)) := by
  obtain ⟨C, hC, Cp, hCp, hlocal⟩ := hμ.2.2.2.2.1
  refine ⟨C, Cp, hC, hCp, ?_⟩
  intro ι σ _ _ x y a ha t ht ρ hρ r hr hxy ε p hε hp
  let e := Fintype.equivFin ι
  have hh := hlocal t ht ρ hρ
  dsimp only at hh
  rw [hr] at hh
  obtain ⟨N, z, Q, F, hmap, hind, hF, hu, hl⟩ :=
    hh _ (x ∘ e.symm) (y ∘ e.symm) (fun j => hxy (e.symm j)) ε hε
  let G (j : ι) (v : LocalIndices z (x j) (C * r) → ℝ) :=
    F (e j) (fun i => v ⟨i.val, by simpa only [Function.comp_apply, Equiv.symm_apply_apply]
      using i.property⟩)
  have heq (w : SingleLabelField N) (j : ι) :
      G j (fun i => w.2 i) = F (e j) (fun i => w.2 i) := rfl
  refine ⟨N, z, Q, G, hmap, hind, fun j => (hF (e j)).1.comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _), ?_⟩
  apply single_label_error_measure _ t ht x y a ha _ hε.le
    (mul_nonneg (hCp p hp).le (Real.rpow_nonneg (by linarith only [hρ]) _))
  · refine (measure_mono ?_).trans hu
    rintro w ⟨j, hj⟩
    exact ⟨e j, by simpa only [Function.comp_apply, Equiv.symm_apply_apply, ← heq]⟩
  · intro b
    refine (measure_mono ?_).trans (hl b p hp)
    rintro w ⟨j, hj, hj'⟩
    exact ⟨e j, by simpa only [Function.comp_apply, Equiv.symm_apply_apply],
      by simpa only [Function.comp_apply, Equiv.symm_apply_apply, ← heq]⟩

end FPPFluctuations.Landscape.Single

end
