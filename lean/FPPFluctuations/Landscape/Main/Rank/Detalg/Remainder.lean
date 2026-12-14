module

public import FPPFluctuations.Landscape.Main.Rank.Expand.Multilinear
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cubic and higher terms in the discrete determinant expansion for ls:618. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open Finset

private theorem abs_entry_mul_abs_entry_le_energy {k : ℕ}
    (B : Matrix (Fin k) (Fin k) ℝ) (i j l m : Fin k) :
    |B i j| * |B l m| ≤ ∑ a : Fin k, ∑ b : Fin k, (B a b) ^ 2 := by
  let energy := ∑ a : Fin k, ∑ b : Fin k, (B a b) ^ 2
  have hentry (a b : Fin k) : (B a b) ^ 2 ≤ energy :=
    (single_le_sum (fun q _ => sq_nonneg (B a q)) (mem_univ b)).trans
      (single_le_sum (fun p _ => sum_nonneg fun q _ => sq_nonneg (B p q)) (mem_univ a))
  calc
    |B i j| * |B l m| ≤ ((B i j) ^ 2 + (B l m) ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|B i j| - |B l m|), sq_abs (B i j), sq_abs (B l m)]
    _ ≤ energy := by linarith only [hentry i j, hentry l m]

private theorem abs_mixed_perm_product_le {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (R ρ : ℝ) (hρ : 0 ≤ ρ)
    (hA : ∀ i j, |A i j| ≤ R) (hB : ∀ i j, |B i j| ≤ R)
    (hinc : ∀ i j, |B i j| ≤ ρ) (S : Finset (Fin k)) (hS : 3 ≤ S.card)
    (σ : Equiv.Perm (Fin k)) :
    |∏ j, rankDetMixed A B S (σ j) j| ≤
      ρ * R ^ (k - 3) * (∑ i : Fin k, ∑ j : Fin k, (B i j) ^ 2) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hS
  let f : Fin k → ℝ := fun j => |rankDetMixed A B S (σ j) j|
  let rest := ((univ.erase a).erase b).erase c
  have hfb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have hfc : c ∈ (univ.erase a).erase b :=
    mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, mem_univ _⟩⟩
  have hcard : rest.card = k - 3 := by
    dsimp only [rest]
    rw [card_erase_of_mem hfc, card_erase_of_mem hfb, card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin]
    omega
  have hrest : (∏ j ∈ rest, f j) ≤ R ^ (k - 3) := by
    calc
      (∏ j ∈ rest, f j) ≤ ∏ _j ∈ rest, R := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
        by_cases hj : j ∈ S
        · simpa only [f, rankDetMixed, Matrix.of_apply, hj, ite_true] using hB (σ j) j
        · simpa only [f, rankDetMixed, Matrix.of_apply, hj, ite_false] using hA (σ j) j
      _ = R ^ (k - 3) := by rw [prod_const, hcard]
  rw [abs_prod]
  change (∏ j, f j) ≤ _
  rw [← mul_prod_erase univ f (mem_univ a), ← mul_prod_erase (univ.erase a) f hfb,
    ← mul_prod_erase ((univ.erase a).erase b) f hfc]
  have hselected (j : Fin k) (hj : j ∈ S) : f j = |B (σ j) j| := by
    simp only [f, rankDetMixed, Matrix.of_apply, hj, ite_true]
  rw [hselected a ha, hselected b hb, hselected c hc]
  calc
    |B (σ a) a| * (|B (σ b) b| * (|B (σ c) c| * ∏ j ∈ rest, f j)) =
        |B (σ a) a| * (|B (σ b) b| * |B (σ c) c|) * (∏ j ∈ rest, f j) := by ring
    _ ≤ ρ * (∑ i : Fin k, ∑ j : Fin k, (B i j) ^ 2) * R ^ (k - 3) :=
      mul_le_mul
        (mul_le_mul (hinc (σ a) a) (abs_entry_mul_abs_entry_le_energy B (σ b) b (σ c) c)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hρ)
        hrest (prod_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg hρ
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := mul_right_comm _ _ _

private theorem abs_mixed_det_le {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (R ρ : ℝ) (hρ : 0 ≤ ρ)
    (hA : ∀ i j, |A i j| ≤ R) (hB : ∀ i j, |B i j| ≤ R)
    (hinc : ∀ i j, |B i j| ≤ ρ) (S : Finset (Fin k)) (hS : 3 ≤ S.card) :
    |(rankDetMixed A B S).det| ≤
      (k.factorial : ℝ) * (ρ * R ^ (k - 3) * (∑ i : Fin k, ∑ j : Fin k, (B i j) ^ 2)) := by
  let bound := ρ * R ^ (k - 3) * (∑ i : Fin k, ∑ j : Fin k, (B i j) ^ 2)
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), bound := by
      refine sum_le_sum fun σ _ => ?_
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, hsign, one_mul]
      exact abs_mixed_perm_product_le A B R ρ hρ hA hB hinc S hS σ
    _ = (k.factorial : ℝ) * bound := by
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- At least three increment columns provide a uniform increment factor and a square-energy
factor in each permutation term. -/
theorem rank_det_sum_abs_mixed_ge_three_le {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (R ρ : ℝ) (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hA : ∀ i j, |A i j| ≤ R) (hB : ∀ i j, |B i j| ≤ R)
    (hinc : ∀ i j, |B i j| ≤ ρ) :
    (∑ S ∈ (Finset.univ.powerset).filter (fun S : Finset (Fin k) => 3 ≤ S.card),
      |(rankDetMixed A B S).det|) ≤
      (k.factorial : ℝ) * (2 : ℝ) ^ k * ρ * R ^ (k - 3) *
        (∑ i : Fin k, ∑ j : Fin k, (B i j) ^ 2) := by
  let subsets := (univ : Finset (Fin k)).powerset.filter (fun S : Finset (Fin k) => 3 ≤ S.card)
  let bound := (k.factorial : ℝ) *
    (ρ * R ^ (k - 3) * (∑ i : Fin k, ∑ j : Fin k, (B i j) ^ 2))
  have hcard : (subsets.card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hc : subsets.card ≤ 2 ^ k := by
      simpa only [card_powerset, card_univ, Fintype.card_fin] using
        (card_filter_le (univ : Finset (Fin k)).powerset (fun S => 3 ≤ S.card))
    exact_mod_cast hc
  have hbound : 0 ≤ bound :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hρ (pow_nonneg hR _))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  calc
    (∑ S ∈ subsets, |(rankDetMixed A B S).det|) ≤ ∑ _S ∈ subsets, bound := by
      refine sum_le_sum fun S hS => ?_
      exact abs_mixed_det_le A B R ρ hρ hA hB hinc S (mem_filter.mp hS).2
    _ = (subsets.card : ℝ) * bound := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * bound := mul_le_mul_of_nonneg_right hcard hbound
    _ = _ := by
      dsimp only [bound]
      ring

end FPPFluctuations.Landscape.Rank
