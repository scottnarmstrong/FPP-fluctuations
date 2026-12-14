module

public import FPPFluctuations.Landscape.Main.Rank.Square.FourthIncrements
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import FPPFluctuations.Landscape.Main.Rank.Partition.Grids
import FPPFluctuations.Landscape.Main.Rank.Partition.InMeasure
import Mathlib.Data.Nat.Find

/-! Interval covariation from convergence on grids starting at zero (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Grids on a fixed interval with a variable number of cells and vanishing mesh. -/
@[expose] def RankIntervalPartitions (a b : ℝ≥0) (m : ℕ → ℕ)
    (π : ∀ n : ℕ, Fin (m n + 2) → ℝ≥0) : Prop :=
  (∀ n, Monotone (π n) ∧ π n 0 = a ∧ π n (Fin.last (m n + 1)) = b) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i : Fin (m n + 1),
    (π n i.succ : ℝ) - π n i.castSucc ≤ ε

/-- A continuous version of covariation characterized by realized products of increments. -/
@[expose] def IsRankCovariation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Q : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t, AEMeasurable (Q t) P) ∧ (∀ᵐ w ∂P, Continuous (fun t => Q t w)) ∧
    ∀ (t : ℝ≥0) (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0), RankTimePartitions t π →
      TendstoInMeasure P (fun n w => ∑ i : Fin (n + 1),
          (X (π n i.succ) w - X (π n i.castSucc) w) *
          (Y (π n i.succ) w - Y (π n i.castSucc) w)) atTop (Q t)

private noncomputable def rankUniformGrid (T : ℝ≥0) (n : ℕ) (i : Fin (n + 2)) : ℝ≥0 :=
  T * (i.val : ℝ≥0) / ((n : ℝ≥0) + 1)

private theorem rank_uniform_grid_partitions (T : ℝ≥0) :
    RankTimePartitions T (rankUniformGrid T) := by
  constructor
  · intro n
    refine ⟨fun i j hij => ?_, by simp [rankUniformGrid], ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) bot_le) bot_le
    · simp [rankUniformGrid, Nat.cast_add, mul_div_cancel_right₀,
        ne_of_gt (show (0 : ℝ≥0) < (n : ℝ≥0) + 1 by positivity)]
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / ε)
    filter_upwards [eventually_ge_atTop N] with n hn i
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hT : (T : ℝ) ≤ ε * ((n : ℝ) + 1) := by
      have hN' := (div_lt_iff₀ hε).mp hN
      have hn' : (N : ℝ) ≤ (n : ℝ) + 1 :=
        (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
      exact (hN'.trans_le (mul_le_mul_of_nonneg_right hn' hε.le)).le.trans_eq (mul_comm _ _)
    simp only [rankUniformGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_add, NNReal.coe_one, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      ← sub_div, mul_add, mul_one, add_sub_cancel_left]
    exact (div_le_iff₀ hden).2 hT

private def rankGridSlot (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => m 0
  | n + 1 => max (rankGridSlot m n + 1) (m (n + 1))

private theorem rank_grid_slot_mono (m : ℕ → ℕ) : StrictMono (rankGridSlot m) :=
  strictMono_nat_of_lt_succ fun n => (Nat.lt_succ_self (rankGridSlot m n)).trans_le
    (le_max_left _ _)

private theorem rank_grid_slot_size (m : ℕ → ℕ) (n : ℕ) : m n ≤ rankGridSlot m n := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_right _ _

private theorem rank_grid_slot_ge (m : ℕ → ℕ) (n : ℕ) : n ≤ rankGridSlot m n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact (Nat.succ_le_succ ih).trans (le_max_left _ _)

private theorem rank_partition_variable_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 2) → ℝ≥0}
    (hπ : RankIntervalPartitions 0 T m π) {K : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hK : ∀ t w, K t t w = 0) {q : Ω → ℝ}
    (hq : ∀ ρ, RankTimePartitions T ρ →
      TendstoInMeasure P (fun n w => ∑ i : Fin (n + 1), K (ρ n i.castSucc) (ρ n i.succ) w)
        atTop q) :
    TendstoInMeasure P (fun n w => ∑ i : Fin (m n + 1), K (π n i.castSucc) (π n i.succ) w)
      atTop q := by
  classical
  let e := rankGridSlot m
  have he := rank_grid_slot_mono m
  let j (k : ℕ) := Nat.findGreatest (fun n => e n ≤ k) k
  have hj (k : ℕ) (hk : e 0 ≤ k) : e (j k) ≤ k :=
    Nat.findGreatest_spec (P := fun n => e n ≤ k) (Nat.zero_le k) hk
  have hjo (n k : ℕ) (hk : e n ≤ k) : n ≤ j k :=
    Nat.le_findGreatest (P := fun l => e l ≤ k) ((rank_grid_slot_ge m n).trans hk) hk
  have hje (n : ℕ) : j (e n) = n :=
    le_antisymm (he.le_iff_le.mp (hj _ (he.monotone (Nat.zero_le n)))) (hjo n _ le_rfl)
  have hpad (k : ℕ) (hk : e 0 ≤ k) :=
    rank_partition_pad (hπ.1 (j k)).1 ((rank_grid_slot_size m (j k)).trans (hj k hk))
  choose p hp using hpad
  let ρ (k : ℕ) : Fin (k + 2) → ℝ≥0 :=
    if hk : e 0 ≤ k then p k hk else rankUniformGrid T k
  have hr : RankTimePartitions T ρ := by
    constructor
    · intro k
      by_cases hk : e 0 ≤ k
      · rw [show ρ k = p k hk from dite_eq_left hk]
        exact ⟨(hp k hk).1, (hp k hk).2.1.trans (hπ.1 _).2.1,
          (hp k hk).2.2.1.trans (hπ.1 _).2.2⟩
      · rw [show ρ k = rankUniformGrid T k from dite_eq_right hk]
        exact (rank_uniform_grid_partitions T).1 k
    · intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hπ.2 ε hε)
      filter_upwards [eventually_ge_atTop (e N)] with k hk i
      have hk0 := (he.monotone (Nat.zero_le N)).trans hk
      rw [show ρ k = p k hk0 from dite_eq_left hk0]
      obtain ⟨l, hl, hr⟩ := (hp k hk0).2.2.2.2.1 i
      exact (sub_le_sub (NNReal.coe_le_coe.mpr hr) (NNReal.coe_le_coe.mpr hl)).trans
        (hN (j k) (hjo N k hk) l)
  have hl := (hq ρ hr).comp he.tendsto_atTop
  apply TendstoInMeasure.congr_left _ hl
  intro n
  apply Filter.EventuallyEq.of_eq
  funext w
  have hn := he.monotone (Nat.zero_le n)
  change (∑ i : Fin (e n + 1), K (ρ (e n) i.castSucc) (ρ (e n) i.succ) w) = _
  rw [show ρ (e n) = p (e n) hn from dite_eq_left hn]
  exact ((hp (e n) hn).2.2.2.2.2 (fun s t => K s t w) (fun t => hK t w)).trans
    (by rw [hje n])

private def rankJoinGrid {m n : ℕ} (u : Fin (m + 2) → ℝ≥0) (v : Fin (n + 2) → ℝ≥0) :
    Fin ((m + 1 + n) + 2) → ℝ≥0 :=
  Fin.addCases (m := m + 1) (n := n + 2) (fun i => u i.castSucc) v

private theorem rank_join_grid_left {m n : ℕ} (u : Fin (m + 2) → ℝ≥0)
    (v : Fin (n + 2) → ℝ≥0) (h : u (Fin.last (m + 1)) = v 0) (i : Fin (m + 1)) :
    rankJoinGrid u v (i.castAdd (n + 1)).castSucc = u i.castSucc ∧
    rankJoinGrid u v (i.castAdd (n + 1)).succ = u i.succ := by
  constructor
  · rw [rankJoinGrid, Fin.castSucc_castAdd, Fin.addCases_left]
  · rw [Fin.succ_castAdd]
    split_ifs with hi
    · rw [rankJoinGrid, Fin.addCases_right, hi, h]
    · rw [rankJoinGrid, Fin.addCases_left]
      rfl

private theorem rank_join_grid_right {m n : ℕ} (u : Fin (m + 2) → ℝ≥0)
    (v : Fin (n + 2) → ℝ≥0) (i : Fin (n + 1)) :
    rankJoinGrid u v (i.natAdd (m + 1)).castSucc = v i.castSucc ∧
    rankJoinGrid u v (i.natAdd (m + 1)).succ = v i.succ := by
  simp only [← Fin.natAdd_castSucc, Fin.succ_natAdd, rankJoinGrid, Fin.addCases_right, and_self]

private theorem rank_partition_interval_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hK : ∀ t w, K t t w = 0) {Q : ℝ≥0 → Ω → ℝ}
    (hQ : ∀ T ρ, RankTimePartitions T ρ →
      TendstoInMeasure P (fun n w => ∑ i : Fin (n + 1), K (ρ n i.castSucc) (ρ n i.succ) w)
        atTop (Q T))
    {a b : ℝ≥0} {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 2) → ℝ≥0}
    (hπ : RankIntervalPartitions a b m π) :
    TendstoInMeasure P (fun n w => ∑ i : Fin (m n + 1), K (π n i.castSucc) (π n i.succ) w)
      atTop (fun w => Q b w - Q a w) := by
  let u := rankUniformGrid a
  have hu : RankTimePartitions a u := rank_uniform_grid_partitions a
  let γ (n : ℕ) := rankJoinGrid (u n) (π n)
  have hgl (n) (i : Fin (n + 1)) :=
    rank_join_grid_left (u n) (π n) ((hu.1 n).2.2.trans (hπ.1 n).2.1.symm) i
  have hgr (n) (i : Fin (m n + 1)) := rank_join_grid_right (u n) (π n) i
  have hg : RankIntervalPartitions 0 b (fun n => n + 1 + m n) γ := by
    constructor
    · intro n
      refine ⟨?_, ?_, ?_⟩
      · apply Fin.monotone_iff_le_succ.mpr
        intro i
        refine Fin.addCases (m := n + 1) (n := m n + 1)
          (motive := fun i => γ n i.castSucc ≤ γ n i.succ) (fun j => ?_) (fun j => ?_) i
        · dsimp only [γ]
          rw [(hgl n j).1, (hgl n j).2]
          exact (hu.1 n).1 (Fin.castSucc_le_succ _)
        · dsimp only [γ]
          rw [(hgr n j).1, (hgr n j).2]
          exact (hπ.1 n).1 (Fin.castSucc_le_succ _)
      · change Fin.addCases (motive := fun _ => ℝ≥0) (fun i : Fin (n + 1) => u n i.castSucc) (π n)
          ((0 : Fin (n + 1)).castAdd (m n + 2)) = 0
        rw [Fin.addCases_left]
        exact (hu.1 n).2.1
      · change Fin.addCases (motive := fun _ => ℝ≥0) (fun i : Fin (n + 1) => u n i.castSucc) (π n)
          ((Fin.last (m n + 1)).natAdd (n + 1)) = b
        rw [Fin.addCases_right]
        exact (hπ.1 n).2.2
    · intro ε hε
      filter_upwards [hu.2 ε hε, hπ.2 ε hε] with n hn hn'
      intro i
      refine Fin.addCases (m := n + 1) (n := m n + 1)
        (motive := fun i => (γ n i.succ : ℝ) - γ n i.castSucc ≤ ε) (fun j => ?_) (fun j => ?_) i
      · dsimp only [γ]
        rw [(hgl n j).1, (hgl n j).2]
        exact hn j
      · dsimp only [γ]
        rw [(hgr n j).1, (hgr n j).2]
        exact hn' j
  have hb := rank_partition_variable_limit hg hK (hQ b)
  apply TendstoInMeasure.congr_left _ (rank_tendstoInMeasure_sub hb (hQ a u hu))
  intro n
  apply Filter.EventuallyEq.of_eq
  funext w
  change (∑ i : Fin (n + 1 + (m n + 1)), K (γ n i.castSucc) (γ n i.succ) w) -
    (∑ i : Fin (n + 1), K (u n i.castSucc) (u n i.succ) w) = _
  rw [Fin.sum_univ_add (a := n + 1) (b := m n + 1)]
  simp only [γ, (hgl n _).1, (hgl n _).2, (hgr n _).1, (hgr n _).2, add_sub_cancel_left]

theorem rank_covariation_interval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Q : ℝ≥0 → Ω → ℝ} (hQ : IsRankCovariation P X Y Q)
    {a b : ℝ≥0} {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 2) → ℝ≥0}
    (hπ : RankIntervalPartitions a b m π) :
    TendstoInMeasure P (fun n w => ∑ i : Fin (m n + 1),
      (X (π n i.succ) w - X (π n i.castSucc) w) *
      (Y (π n i.succ) w - Y (π n i.castSucc) w)) atTop (fun w => Q b w - Q a w) :=
  rank_partition_interval_limit
    (K := fun s t w => (X t w - X s w) * (Y t w - Y s w))
    (fun t w => by simp) hQ.2.2 hπ

theorem rank_conditional_covariation_interval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X Y Q : ℝ≥0 → Ω → ℝ}
    (hQ : ∀ (T : ℝ≥0) (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0), RankTimePartitions T π →
      TendstoInMeasure P (fun n w => ∑ i : Fin (n + 1),
        P[(fun v => (X (π n i.succ) v - X (π n i.castSucc) v) *
          (Y (π n i.succ) v - Y (π n i.castSucc) v)) | ℱ (π n i.castSucc)] w) atTop (Q T))
    {a b : ℝ≥0} {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 2) → ℝ≥0}
    (hπ : RankIntervalPartitions a b m π) :
    TendstoInMeasure P (fun n w => ∑ i : Fin (m n + 1),
      P[(fun v => (X (π n i.succ) v - X (π n i.castSucc) v) *
        (Y (π n i.succ) v - Y (π n i.castSucc) v)) | ℱ (π n i.castSucc)] w)
      atTop (fun w => Q b w - Q a w) := by
  refine rank_partition_interval_limit
    (K := fun s t => P[(fun v => (X t v - X s v) * (Y t v - Y s v)) | ℱ s]) ?_ hQ hπ
  intro t w
  have hz : (fun v => (X t v - X t v) * (Y t v - Y t v)) = 0 := by
    funext v
    simp
  rw [hz, condExp_zero, Pi.zero_apply]

end FPPFluctuations.Landscape.Rank
