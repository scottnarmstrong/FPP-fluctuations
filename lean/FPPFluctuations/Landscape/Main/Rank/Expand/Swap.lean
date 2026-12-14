module

public import FPPFluctuations.Landscape.Main.Rank.Expand.Multilinear
import Mathlib.Algebra.Module.Basic

/-! Pairing the two row assignments to two chosen increment columns at ls:618. -/

open scoped BigOperators

namespace FPPFluctuations.Landscape.Rank

open Finset

/-- The signed sum of the background factors for a fixed assignment of two columns. -/
@[expose] public noncomputable def rankDetPairCoeff {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (i k' j l : Fin k) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ j = i ∧ σ l = k'),
    Equiv.Perm.sign σ • ∏ a ∈ Finset.univ.filter (fun a => a ≠ j ∧ a ≠ l), A (σ a) a

private noncomputable def signedBackground {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (j l : Fin k) (σ : Equiv.Perm (Fin k)) : ℝ :=
  Equiv.Perm.sign σ • ∏ a ∈ univ.filter (fun a => a ≠ j ∧ a ≠ l), A (σ a) a

private theorem signedBackground_swap {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {j l : Fin k} (hjl : j ≠ l) (σ : Equiv.Perm (Fin k)) :
    signedBackground A j l (σ * Equiv.swap j l) = -signedBackground A j l σ := by
  have hprod :
      (∏ a ∈ univ.filter (fun a => a ≠ j ∧ a ≠ l), A ((σ * Equiv.swap j l) a) a) =
        ∏ a ∈ univ.filter (fun a => a ≠ j ∧ a ≠ l), A (σ a) a := by
    refine prod_congr rfl fun a ha => ?_
    have h := (mem_filter.mp ha).2
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  simp only [signedBackground, hprod, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hjl,
    mul_neg, mul_one, Units.neg_smul]

private theorem det_pair_leibniz {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    {j l : Fin k} (hjl : j ≠ l) :
    (rankDetMixed A B {j, l}).det =
      ∑ σ : Equiv.Perm (Fin k), signedBackground A j l σ * (B (σ j) j * B (σ l) l) := by
  rw [Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  have hin : univ.filter (fun a : Fin k => a ∈ ({j, l} : Finset (Fin k))) = {j, l} := by
    ext a
    simp
  have hout : univ.filter (fun a : Fin k => a ∉ ({j, l} : Finset (Fin k))) =
      univ.filter (fun a => a ≠ j ∧ a ≠ l) := by
    ext a
    simp [not_or]
  simp only [rankDetMixed, Matrix.of_apply, prod_ite, hin, hout, prod_pair hjl, signedBackground]
  rw [mul_comm (B (σ j) j * B (σ l) l), smul_mul_assoc]

private theorem sum_opposite_row_order {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    {j l : Fin k} (hjl : j ≠ l) :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin k) => σ l < σ j),
      signedBackground A j l σ * (B (σ j) j * B (σ l) l)) =
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin k) => σ j < σ l),
      -(signedBackground A j l σ * (B (σ j) l * B (σ l) j)) := by
  refine sum_bij' (fun σ _ => σ * Equiv.swap j l) (fun σ _ => σ * Equiv.swap j l)
    ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simpa only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right] using hσ
  · intro σ hσ
    simpa only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right] using hσ
  · intro σ _
    apply Equiv.ext
    intro a
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  · intro σ _
    apply Equiv.ext
    intro a
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  · intro σ _
    simp only [signedBackground_swap A hjl, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, neg_mul, neg_neg]
    rw [mul_comm (B (σ j) j) (B (σ l) l)]

private theorem det_pair_sum_increasing {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    {j l : Fin k} (hjl : j ≠ l) :
    (rankDetMixed A B {j, l}).det =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin k) => σ j < σ l),
        signedBackground A j l σ * (B (σ j) j * B (σ l) l - B (σ j) l * B (σ l) j) := by
  rw [det_pair_leibniz A B hjl]
  have hopposite : univ.filter (fun σ : Equiv.Perm (Fin k) => ¬ σ j < σ l) =
      univ.filter (fun σ : Equiv.Perm (Fin k) => σ l < σ j) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (fun he => hjl (σ.injective he.symm)), le_of_lt⟩
  rw [← sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm (Fin k) => σ j < σ l),
    hopposite, sum_opposite_row_order A B hjl, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => by rw [← sub_eq_add_neg, ← mul_sub]

/-- The two-column term is a sum over ordered row pairs of the corresponding minors. -/
public theorem rank_det_mixed_pair {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    {j l : Fin k} (hjl : j < l) :
    (rankDetMixed A B {j, l}).det =
      ∑ i : Fin k, ∑ k' ∈ univ.filter (fun k' => i < k'),
        rankDetPairCoeff A i k' j l * (B i j * B k' l - B i l * B k' j) := by
  let increasing := univ.filter (fun σ : Equiv.Perm (Fin k) => σ j < σ l)
  let term (σ : Equiv.Perm (Fin k)) :=
    signedBackground A j l σ * (B (σ j) j * B (σ l) l - B (σ j) l * B (σ l) j)
  rw [det_pair_sum_increasing A B hjl.ne]
  change ∑ σ ∈ increasing, term σ = _
  rw [← sum_fiberwise increasing (fun σ => σ j) term]
  refine sum_congr rfl fun i _ => ?_
  have hmaps : ∀ σ ∈ increasing.filter (fun σ => σ j = i),
      σ l ∈ univ.filter (fun k' => i < k') := by
    intro σ hσ
    have hi := (mem_filter.mp hσ).2
    have hlt := (mem_filter.mp (mem_filter.mp hσ).1).2
    exact mem_filter.mpr ⟨mem_univ _, hi ▸ hlt⟩
  rw [← sum_fiberwise_of_maps_to hmaps term]
  refine sum_congr rfl fun k' hk' => ?_
  have hlt := (mem_filter.mp hk').2
  have hfiber : ((increasing.filter (fun σ => σ j = i)).filter (fun σ => σ l = k')) =
      univ.filter (fun σ : Equiv.Perm (Fin k) => σ j = i ∧ σ l = k') := by
    ext σ
    simp only [increasing, mem_filter, mem_univ, true_and, and_assoc]
    exact ⟨And.right, fun h => ⟨h.1.symm ▸ h.2.symm ▸ hlt, h⟩⟩
  rw [hfiber, rankDetPairCoeff, sum_mul]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨hi, hk⟩ := (mem_filter.mp hσ).2
  simp only [term, signedBackground, hi, hk]

end FPPFluctuations.Landscape.Rank
