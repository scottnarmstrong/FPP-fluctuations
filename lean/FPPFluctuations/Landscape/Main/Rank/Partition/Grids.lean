module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-! Common refinements and terminal padding of deterministic grids. -/

public section

open Filter Set
open scoped BigOperators NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_partition_containing_cell {m : ℕ} {u : Fin (m + 2) → ℝ≥0}
    {x y : ℝ≥0} (hx : u 0 ≤ x) (hy : y ≤ u (Fin.last (m + 1)))
    (hgap : ∀ k, ¬ (x < u k ∧ u k < y)) :
    ∃ j : Fin (m + 1), u j.castSucc ≤ x ∧ y ≤ u j.succ := by
  classical
  let s := Finset.univ.filter (fun j : Fin (m + 1) => u j.castSucc ≤ x)
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let j := s.max' hs
  have hj : u j.castSucc ≤ x := (Finset.mem_filter.mp (s.max'_mem hs)).2
  refine ⟨j, hj, ?_⟩
  by_cases hjlast : j = Fin.last m
  · simpa only [hjlast, Fin.succ_last] using hy
  · have hjlt : j.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
      (fun h => hjlast (Fin.ext h))
    let k : Fin (m + 1) := ⟨j.val + 1, by omega⟩
    have hkj : j < k := Nat.lt_succ_self _
    have hk : k.castSucc = j.succ := Fin.ext rfl
    by_contra h
    have hu : x < u j.succ := by
      by_contra h'
      have hks : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ le_of_not_gt h'⟩
      exact (not_lt_of_ge (s.le_max' k hks)) hkj
    exact hgap j.succ ⟨hu, lt_of_not_ge h⟩

theorem rank_partition_common_refinement {m n : ℕ} {u : Fin (m + 2) → ℝ≥0}
    {v : Fin (n + 2) → ℝ≥0} (hu : Monotone u) (hv : Monotone v)
    (hfirst : u 0 = v 0) (hlast : u (Fin.last (m + 1)) = v (Fin.last (n + 1))) :
    ∃ (r : ℕ) (w : Fin (r + 2) → ℝ≥0),
      Monotone w ∧ w 0 = u 0 ∧ w (Fin.last (r + 1)) = u (Fin.last (m + 1)) ∧
      Set.range w = Set.range u ∪ Set.range v ∧
      (∀ i : Fin (r + 1), ∃ j : Fin (m + 1),
        u j.castSucc ≤ w i.castSucc ∧ w i.succ ≤ u j.succ) ∧
      (∀ i : Fin (r + 1), ∃ j : Fin (n + 1),
        v j.castSucc ≤ w i.castSucc ∧ w i.succ ≤ v j.succ) := by
  classical
  let s := Finset.univ.image u ∪ Finset.univ.image v
  have hs : (↑s : Set ℝ≥0) = Set.range u ∪ Set.range v := by
    ext z
    simp [s]
  have h0 : u 0 ∈ s := by
    rw [← Finset.mem_coe, hs]
    exact Or.inl (Set.mem_range_self _)
  have hT : u (Fin.last (m + 1)) ∈ s := by
    rw [← Finset.mem_coe, hs]
    exact Or.inl (Set.mem_range_self _)
  have hb (z : ℝ≥0) (hz : z ∈ s) : u 0 ≤ z ∧ z ≤ u (Fin.last (m + 1)) := by
    rw [← Finset.mem_coe, hs] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨hu (Fin.zero_le _), hu (Fin.le_last _)⟩
    · exact ⟨hfirst ▸ hv (Fin.zero_le _), hlast ▸ hv (Fin.le_last _)⟩
  suffices hgrid : ∃ (r : ℕ) (w : Fin (r + 2) → ℝ≥0), Monotone w ∧
      w 0 = u 0 ∧ w (Fin.last (r + 1)) = u (Fin.last (m + 1)) ∧
      Set.range w = (↑s : Set ℝ≥0) ∧
      ∀ i : Fin (r + 1), ∀ z ∈ s, ¬ (w i.castSucc < z ∧ z < w i.succ) by
    obtain ⟨r, w, hw, hw0, hwT, hr, hgap⟩ := hgrid
    refine ⟨r, w, hw, hw0, hwT, hr.trans hs, fun i => ?_, fun i => ?_⟩
    · apply rank_partition_containing_cell (hw0 ▸ hw (Fin.zero_le _))
        (hwT ▸ hw (Fin.le_last _))
      intro k
      exact hgap i _ (by rw [← Finset.mem_coe, hs]; exact Or.inl (Set.mem_range_self k))
    · apply rank_partition_containing_cell ((hw0.trans hfirst) ▸ hw (Fin.zero_le _))
        ((hwT.trans hlast) ▸ hw (Fin.le_last _))
      intro k
      exact hgap i _ (by rw [← Finset.mem_coe, hs]; exact Or.inr (Set.mem_range_self k))
  by_cases he : u 0 = u (Fin.last (m + 1))
  · refine ⟨0, fun _ => u 0, fun _ _ _ => le_rfl, rfl, he, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact h0
      · intro hz
        exact ⟨0, le_antisymm (hb z hz).1 ((hb z hz).2.trans_eq he.symm)⟩
    · exact fun _ _ _ h => (lt_asymm h.1 h.2)
  · have hc : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨_, h0, _, hT, he⟩
    let r := s.card - 2
    have hr : s.card = r + 2 := by dsimp [r]; omega
    let w := s.orderEmbOfFin hr
    have hw := w.monotone
    have hwmem (i) : w i ∈ s := Finset.orderEmbOfFin_mem s hr i
    have hwr : Set.range w = (↑s : Set ℝ≥0) := Finset.range_orderEmbOfFin s hr
    refine ⟨r, w, hw, ?_, ?_, hwr, ?_⟩
    · obtain ⟨i, hi⟩ := hwr.symm ▸ (show u 0 ∈ (↑s : Set ℝ≥0) from h0)
      exact le_antisymm ((hw (Fin.zero_le i)).trans_eq hi) (hb _ (hwmem _)).1
    · obtain ⟨i, hi⟩ := hwr.symm ▸
        (show u (Fin.last (m + 1)) ∈ (↑s : Set ℝ≥0) from hT)
      exact le_antisymm (hb _ (hwmem _)).2 (hi ▸ hw (Fin.le_last i))
    · intro i z hz h
      obtain ⟨k, rfl⟩ := hwr.symm ▸ (show z ∈ (↑s : Set ℝ≥0) from hz)
      have h₁ := w.lt_iff_lt.mp h.1
      have h₂ := w.lt_iff_lt.mp h.2
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      omega

private def rankPadIndex (m k : ℕ) : Fin (m + 2) :=
  ⟨min k (m + 1), (min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩

private theorem rank_pad_index_eq {m k : ℕ} (hk : k ≤ m + 1) :
    rankPadIndex m k = ⟨k, Nat.lt_succ_of_le hk⟩ :=
  Fin.ext (min_eq_left hk)

private theorem rank_pad_index_last {m k : ℕ} (hk : m + 1 ≤ k) :
    rankPadIndex m k = Fin.last (m + 1) :=
  Fin.ext (min_eq_right hk)

private theorem rank_partition_pad_sum {m n : ℕ} (hmn : m ≤ n)
    (u : Fin (m + 2) → ℝ≥0) (F : ℝ≥0 → ℝ≥0 → ℝ) (hF : ∀ t, F t t = 0) :
    (∑ i : Fin (n + 1), F (u (rankPadIndex m i.val)) (u (rankPadIndex m (i.val + 1)))) =
      ∑ i : Fin (m + 1), F (u i.castSucc) (u i.succ) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    apply Finset.sum_congr rfl
    intro i _
    rw [rank_pad_index_eq (Nat.le_of_lt i.isLt), rank_pad_index_eq (Nat.succ_le_of_lt i.isLt)]
    rfl
  | succ n hmn ih =>
    rw [Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc, Fin.val_last, rank_pad_index_last (show m + 1 ≤ n + 1 by omega),
      rank_pad_index_last (show m + 1 ≤ n + 1 + 1 by omega), hF, add_zero] using ih

theorem rank_partition_pad {m n : ℕ} {u : Fin (m + 2) → ℝ≥0}
    (hu : Monotone u) (hmn : m ≤ n) :
    ∃ w : Fin (n + 2) → ℝ≥0, Monotone w ∧ w 0 = u 0 ∧
      w (Fin.last (n + 1)) = u (Fin.last (m + 1)) ∧
      Set.range w = Set.range u ∧
      (∀ i : Fin (n + 1), ∃ j : Fin (m + 1),
        u j.castSucc ≤ w i.castSucc ∧ w i.succ ≤ u j.succ) ∧
      ∀ (F : ℝ≥0 → ℝ≥0 → ℝ), (∀ t, F t t = 0) →
        (∑ i : Fin (n + 1), F (w i.castSucc) (w i.succ)) =
          ∑ i : Fin (m + 1), F (u i.castSucc) (u i.succ) := by
  let w (i : Fin (n + 2)) := u (rankPadIndex m i.val)
  refine ⟨w, fun i j hij => hu (Fin.le_iff_val_le_val.mpr (min_le_min_right _ (Fin.le_iff_val_le_val.mp hij))), rfl, ?_, ?_, ?_,
    rank_partition_pad_sum hmn u⟩
  · exact congrArg u (rank_pad_index_last (Nat.succ_le_succ hmn))
  · ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_range_self _
    · rintro ⟨i, rfl⟩
      exact ⟨i.castLE (by omega), congrArg u (rank_pad_index_eq (Nat.le_of_lt_succ i.isLt))⟩
  · intro i
    by_cases hi : i.val < m + 1
    · refine ⟨⟨i.val, hi⟩, ?_, ?_⟩
      · exact le_of_eq (congrArg u (rank_pad_index_eq (Nat.le_of_lt hi))).symm
      · exact le_of_eq (congrArg u (rank_pad_index_eq (Nat.succ_le_of_lt hi)))
    · refine ⟨Fin.last m, ?_, ?_⟩
      · change u (Fin.last m).castSucc ≤ u (rankPadIndex m i.val)
        rw [rank_pad_index_last (le_of_not_gt hi)]
        exact hu (Fin.le_last _)
      · exact le_of_eq (congrArg u (rank_pad_index_last ((le_of_not_gt hi).trans (Nat.le_succ i.val))))

end FPPFluctuations.Landscape.Rank
