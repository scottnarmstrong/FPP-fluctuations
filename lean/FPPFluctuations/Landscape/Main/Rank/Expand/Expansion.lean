module

public import FPPFluctuations.Landscape.Main.Rank.Expand.Swap
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Probability.Notation

/-! Collect the determinant increment by the number of columns taken from the increment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open Finset

private theorem sum_singleton_columns {k : ℕ} (f : Finset (Fin k) → ℝ) :
    (∑ S ∈ univ.powerset.filter (fun S : Finset (Fin k) => S.card = 1), f S) =
      ∑ j : Fin k, f {j} := by
  symm
  refine sum_bij (fun j _ => {j}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    simp
  · intro a _ b _ hab
    exact singleton_injective hab
  · intro S hS
    obtain ⟨j, rfl⟩ := card_eq_one.mp (mem_filter.mp hS).2
    exact ⟨j, mem_univ _, rfl⟩

private theorem sum_pair_columns {k : ℕ} (f : Finset (Fin k) → ℝ) :
    (∑ S ∈ univ.powerset.filter (fun S : Finset (Fin k) => S.card = 2), f S) =
      ∑ j : Fin k, ∑ l ∈ univ.filter (fun l => j < l), f {j, l} := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hp' := (mem_filter.mp (mem_sigma.mp hp).2).2
    simp [card_pair (ne_of_lt hp')]
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq (h : ({a, b} : Finset (Fin k)) = {c, d})
    have hab := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hcd := (mem_filter.mp (mem_sigma.mp hq).2).2
    have ha : a ∈ ({c, d} : Finset (Fin k)) := h ▸ mem_insert_self _ _
    have hc : c ∈ ({a, b} : Finset (Fin k)) := h.symm ▸ mem_insert_self _ _
    change a < b at hab
    change c < d at hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    have hac : a = c := le_antisymm
      (hc.elim (fun hc' => hc'.ge) (fun hc' => hc' ▸ hab.le))
      (ha.elim (fun ha' => ha'.ge) (fun ha' => ha' ▸ hcd.le))
    subst c
    have hb : b ∈ ({a, d} : Finset (Fin k)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    have hbd : b = d := Finset.mem_singleton.mp ((Finset.mem_insert.mp hb).resolve_left hab.ne')
    subst d
    rfl
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hS).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨⟨a, b⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩, rfl⟩
    · exact ⟨⟨b, a⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hgt⟩⟩,
        pair_comm _ _⟩

private theorem sum_columns_by_degree {k : ℕ} (f : Finset (Fin k) → ℝ) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, f S) =
      f ∅ + (∑ j : Fin k, f {j}) +
        (∑ j : Fin k, ∑ l ∈ univ.filter (fun l => j < l), f {j, l}) +
        ∑ S ∈ univ.powerset.filter (fun S : Finset (Fin k) => 3 ≤ S.card), f S := by
  let subsets := (univ : Finset (Fin k)).powerset
  have hsplit : (∑ S ∈ subsets, f S) =
      (∑ d ∈ range 3, ∑ S ∈ subsets.filter (fun S => S.card = d), f S) +
        ∑ S ∈ subsets.filter (fun S => 3 ≤ S.card), f S := by
    rw [sum_fiberwise_eq_sum_filter]
    simpa only [Finset.mem_range, not_lt] using
      (sum_filter_add_sum_filter_not subsets (fun S => S.card < 3) f).symm
  have hzero : subsets.filter (fun S => S.card = 0) = {∅} := by
    ext S
    simp [subsets]
  have hrange : range 3 = ({2, 1, 0} : Finset ℕ) := by decide
  rw [hsplit, hrange, sum_insert (by decide : 2 ∉ ({1, 0} : Finset ℕ)),
    sum_insert (by decide : 1 ∉ ({0} : Finset ℕ)), sum_singleton, hzero, sum_singleton]
  dsimp only [subsets]
  rw [sum_singleton_columns, sum_pair_columns]
  abel

/-- The determinant increment consists of linear terms, paired quadratic terms, and the sum
indexed by choices of at least three increment columns. -/
public theorem rank_det_increment_expansion {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    (A + B).det - A.det =
      (∑ j : Fin k, (rankDetMixed A B {j}).det) +
      (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l => j < l),
        ∑ i : Fin k, ∑ k' ∈ Finset.univ.filter (fun k' => i < k'),
          rankDetPairCoeff A i k' j l * (B i j * B k' l - B i l * B k' j)) +
      ∑ S ∈ (Finset.univ.powerset).filter (fun S : Finset (Fin k) => 3 ≤ S.card),
        (rankDetMixed A B S).det := by
  have hempty : rankDetMixed A B ∅ = A := by
    ext i j
    simp [rankDetMixed]
  rw [rank_det_add_eq_sum_mixed, sum_columns_by_degree (fun S => (rankDetMixed A B S).det), hempty]
  have hpairs :
      (∑ j : Fin k, ∑ l ∈ univ.filter (fun l => j < l), (rankDetMixed A B {j, l}).det) =
        ∑ j : Fin k, ∑ l ∈ univ.filter (fun l => j < l),
          ∑ i : Fin k, ∑ k' ∈ univ.filter (fun k' => i < k'),
            rankDetPairCoeff A i k' j l * (B i j * B k' l - B i l * B k' j) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
    exact rank_det_mixed_pair A B (mem_filter.mp hl).2
  rw [hpairs]
  abel

end FPPFluctuations.Landscape.Rank
