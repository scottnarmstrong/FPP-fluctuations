module

public import FPPFluctuations.Landscape.Main.Rank.Association.PathDensity
public import FPPFluctuations.Landscape.Main.Rank.Transition.Kernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.WithDensity

/-! Backward survival weights and the factorization of the conditioned height law at ls:466. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Coordinatewise restrictions on a finite vector of heights. -/
def rankHeightEvent {n : ℕ} (A : Fin n → Set ℝ) : Set (Fin n → ℝ) :=
  univ.pi A

theorem rank_measurableSet_heightEvent {n : ℕ} {A : Fin n → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) : MeasurableSet (rankHeightEvent A) :=
  .univ_pi hA

private theorem cons_mem_heightEvent {n : ℕ} {A : Fin (n + 1) → Set ℝ} (x : ℝ)
    (v : Fin n → ℝ) :
    Fin.cons x v ∈ rankHeightEvent A ↔ x ∈ A 0 ∧ v ∈ rankHeightEvent (fun i => A i.succ) := by
  simp only [rankHeightEvent, mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

/-- Probability of satisfying every remaining constraint given a starting height. -/
noncomputable def rankHeightSurvival {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    (A : Fin n → Set ℝ) (z : ℝ) : ℝ≥0∞ :=
  rankHeightLaw m T z (rankHeightEvent A)

theorem rank_measurable_heightSurvival {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    {A : Fin n → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (rankHeightSurvival m T A) := by
  change Measurable (fun z => rankHeightLaw m T z (rankHeightEvent A))
  simp_rw [← rank_heightKernel_apply]
  exact (rankHeightKernel m T).measurable_coe (rank_measurableSet_heightEvent hA)

theorem rank_heightSurvival_le_one {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    (A : Fin n → Set ℝ) (z : ℝ) : rankHeightSurvival m T A z ≤ 1 :=
  prob_le_one

/-- Weight at the next height, including its constraint and survival of the tail. -/
noncomputable def rankHeightWeight {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0)
    (A : Fin (n + 1) → Set ℝ) : ℝ → ℝ≥0∞ :=
  (A 0).indicator (rankHeightSurvival m (fun i => T i.succ) (fun i => A i.succ))

theorem rank_measurable_heightWeight {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0)
    {A : Fin (n + 1) → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (rankHeightWeight m T A) :=
  (rank_measurable_heightSurvival m _ (fun i => hA i.succ)).indicator (hA 0)

theorem rank_heightWeight_le_one {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0)
    (A : Fin (n + 1) → Set ℝ) (x : ℝ) : rankHeightWeight m T A x ≤ 1 := by
  by_cases hx : x ∈ A 0
  · rw [rankHeightWeight, indicator_of_mem hx]
    exact rank_heightSurvival_le_one m _ _ x
  · rw [rankHeightWeight, indicator_of_notMem hx]
    exact zero_le_one

theorem rank_lintegral_restrict_heightLaw_succ {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0)
    {A : Fin (n + 1) → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (z : ℝ)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v ∂(rankHeightLaw m T z).restrict (rankHeightEvent A)) =
      ∫⁻ x, (A 0).indicator (fun y =>
        ∫⁻ v, F (Fin.cons y v) ∂(rankHeightLaw m (fun i => T i.succ) y).restrict
          (rankHeightEvent (fun i => A i.succ))) x
        ∂gaussianReal (m * (T 0 : ℝ) + z) (2 * T 0) := by
  have hS := rank_measurableSet_heightEvent hA
  rw [← lintegral_indicator hS, rank_lintegral_heightLaw_succ m T z (hF.indicator hS)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A 0
  · rw [indicator_of_mem hx, ← lintegral_indicator
      (rank_measurableSet_heightEvent (fun i => hA i.succ))]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ rankHeightEvent (fun i => A i.succ)
    · rw [indicator_of_mem ((cons_mem_heightEvent x v).2 ⟨hx, hv⟩), indicator_of_mem hv]
    · rw [indicator_of_notMem (fun h => hv ((cons_mem_heightEvent x v).1 h).2),
        indicator_of_notMem hv]
  · rw [indicator_of_notMem hx, ← lintegral_zero]
    exact lintegral_congr fun v =>
      indicator_of_notMem (fun h => hx ((cons_mem_heightEvent x v).1 h).1) _

theorem rank_heightSurvival_succ {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0)
    {A : Fin (n + 1) → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (z : ℝ) :
    rankHeightSurvival m T A z =
      ∫⁻ x, rankHeightWeight m T A x ∂gaussianReal (m * (T 0 : ℝ) + z) (2 * T 0) := by
  change rankHeightLaw m T z (rankHeightEvent A) = ∫⁻ x, (A 0).indicator
    (fun y => rankHeightLaw m (fun i => T i.succ) y (rankHeightEvent (fun i => A i.succ))) x
    ∂gaussianReal (m * (T 0 : ℝ) + z) (2 * T 0)
  simpa only [lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, one_mul] using
    (rank_lintegral_restrict_heightLaw_succ m T hA z (F := fun _ => 1) measurable_const)

theorem rank_heightSurvival_pos {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    {A : Fin n → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hT : ∀ i, 0 < T i)
    (hupper : ∀ i, ∃ b : ℝ, Ioi b ⊆ A i) (z : ℝ) :
    0 < rankHeightSurvival m T A z := by
  induction n generalizing z with
  | zero =>
    have h : rankHeightEvent A = univ := eq_univ_of_forall fun v =>
      mem_univ_pi.mpr fun i => Fin.elim0 i
    rw [rankHeightSurvival, h, measure_univ]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨b, hb⟩ := hupper 0
    rw [rank_heightSurvival_succ m T hA z]
    refine (rank_survivorNormalizer_bounds (hT 0) (rank_measurable_heightWeight m T hA)
      (rank_heightWeight_le_one m T A) (a := b) ?_ _).1
    intro x hx
    rw [rankHeightWeight, indicator_of_mem (hb hx)]
    exact ih _ (fun i => hA i.succ) (fun i => hT i.succ) (fun i => hupper i.succ) x

/-- The height kernel restricted by the constraints and normalized at each start. -/
noncomputable def rankConditionedHeights {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    (A : Fin n → Set ℝ) (z : ℝ) : Measure (Fin n → ℝ) :=
  (rankHeightSurvival m T A z)⁻¹ • (rankHeightLaw m T z).restrict (rankHeightEvent A)

/-- Bundled conditioned height law for composing it with the first transition. -/
noncomputable def rankConditionedHeightKernel {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    {A : Fin n → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) : Kernel ℝ (Fin n → ℝ) where
  toFun := rankConditionedHeights m T A
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [rankConditionedHeights, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    simp_rw [← rank_heightKernel_apply]
    exact (rank_measurable_heightSurvival m T hA).inv.mul
      ((rankHeightKernel m T).measurable_coe (hS.inter (rank_measurableSet_heightEvent hA)))

theorem rank_conditionedHeightKernel_apply {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    {A : Fin n → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (z : ℝ) :
    rankConditionedHeightKernel m T hA z = rankConditionedHeights m T A z := rfl

theorem rank_conditionedHeights_probability {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    {A : Fin n → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hT : ∀ i, 0 < T i)
    (hupper : ∀ i, ∃ b : ℝ, Ioi b ⊆ A i) (z : ℝ) :
    IsProbabilityMeasure (rankConditionedHeights m T A z) := by
  constructor
  rw [rankConditionedHeights, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (rank_heightSurvival_pos m T hA hT hupper z).ne'
    ((rank_heightSurvival_le_one m T A z).trans_lt ENNReal.one_lt_top).ne

theorem rank_conditionedHeightKernel_markov {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0)
    {A : Fin n → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hT : ∀ i, 0 < T i)
    (hupper : ∀ i, ∃ b : ℝ, Ioi b ⊆ A i) :
    IsMarkovKernel (rankConditionedHeightKernel m T hA) :=
  ⟨rank_conditionedHeights_probability m T hA hT hupper⟩

private theorem lintegral_survivor_step {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0)
    {A : Fin (n + 1) → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hT : ∀ i, 0 < T i)
    (hupper : ∀ i, ∃ b : ℝ, Ioi b ⊆ A i) (z : ℝ)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v ∂rankConditionedHeights m T A z) =
      ∫⁻ x, ∫⁻ v, F (Fin.cons x v) ∂rankConditionedHeightKernel m
        (fun i => T i.succ) (fun i => hA i.succ) x
        ∂rankSurvivorKernel (T 0) (rankHeightWeight m T A) (m * (T 0 : ℝ) + z) := by
  let κ := rankConditionedHeightKernel m (fun i => T i.succ) (fun i => hA i.succ)
  have : IsMarkovKernel κ :=
    rank_conditionedHeightKernel_markov m _ _ (fun i => hT i.succ) (fun i => hupper i.succ)
  have hmeas : Measurable (fun x => ∫⁻ v, F (Fin.cons x v) ∂κ x) :=
    (hF.comp (rank_measurable_cons measurable_fst measurable_snd)).lintegral_kernel_prod_right'
  rw [rankConditionedHeights, lintegral_smul_measure, rank_lintegral_restrict_heightLaw_succ m T hA z hF,
    rankSurvivorKernel, lintegral_smul_measure, ← rank_heightSurvival_succ m T hA z,
    lintegral_withDensity_eq_lintegral_mul _ (rank_measurable_heightWeight m T hA) hmeas]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A 0
  · let Q := rankHeightSurvival m (fun i => T i.succ) (fun i => A i.succ) x
    have hQ : Q ≠ 0 :=
      (rank_heightSurvival_pos m _ (fun i => hA i.succ) (fun i => hT i.succ)
        (fun i => hupper i.succ) x).ne'
    have hQtop : Q ≠ ∞ :=
      ((rank_heightSurvival_le_one m (fun i => T i.succ) (fun i => A i.succ) x).trans_lt
        ENNReal.one_lt_top).ne
    rw [Pi.mul_apply, indicator_of_mem hx, rankHeightWeight, indicator_of_mem hx,
      rank_conditionedHeightKernel_apply, rankConditionedHeights, lintegral_smul_measure,
      smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hQ hQtop, one_mul]
  · simp only [rankHeightWeight, Pi.mul_apply, indicator_of_notMem hx, zero_mul]

theorem rank_conditionedHeights_succ {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0)
    {A : Fin (n + 1) → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hT : ∀ i, 0 < T i)
    (hupper : ∀ i, ∃ b : ℝ, Ioi b ⊆ A i) (z : ℝ) :
    rankConditionedHeights m T A z =
      ((rankSurvivorKernel (T 0) (rankHeightWeight m T A) (m * (T 0 : ℝ) + z)) ⊗ₘ
        rankConditionedHeightKernel m (fun i => T i.succ) (fun i => hA i.succ)).map
          (fun p => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
  have : IsMarkovKernel (rankConditionedHeightKernel m (fun i => T i.succ) (fun i => hA i.succ)) :=
    rank_conditionedHeightKernel_markov m _ _ (fun i => hT i.succ) (fun i => hupper i.succ)
  obtain ⟨b, hb⟩ := hupper 0
  have hpos : ∀ x > b, 0 < rankHeightWeight m T A x := by
    intro x hx
    rw [rankHeightWeight, indicator_of_mem (hb hx)]
    exact rank_heightSurvival_pos m _ (fun i => hA i.succ) (fun i => hT i.succ)
      (fun i => hupper i.succ) x
  have := rank_isProbabilityMeasure_survivorKernel (hT 0)
    (rank_measurable_heightWeight m T hA) (rank_heightWeight_le_one m T A) hpos
    (m * (T 0 : ℝ) + z)
  have hc : Measurable (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) :=
    rank_measurable_cons measurable_fst measurable_snd
  ext S hS
  have hF : Measurable (S.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)) := measurable_const.indicator hS
  have hFc : Measurable (fun p : ℝ × (Fin n → ℝ) => S.indicator 1 (Fin.cons (α := fun _ => ℝ) p.1 p.2)) :=
    hF.comp hc
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, lintegral_map hF hc,
    Measure.lintegral_compProd hFc]
  exact lintegral_survivor_step m T hA hT hupper z hF

end FPPFluctuations.Landscape.Rank
