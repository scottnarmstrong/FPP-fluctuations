module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort

/-! Complementary-minor expansion for a sum of two matrices, as used in ls:727. -/

public section

open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open Finset Matrix

/-- The increasing embedding of a finite index set of the prescribed cardinality. -/
noncomputable def cofactorEmbedding {k r : ℕ} (s : Finset (Fin k)) (h : s.card = r) :
    Fin r ↪ Fin k :=
  (s.orderEmbOfFin h).toEmbedding

private def cofactorMasked {k : ℕ} (s t : Finset (Fin k))
    (A H : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun i j => if i ∈ t ↔ j ∈ s then (if j ∈ s then A i j else H i j) else 0

private theorem cofactor_det_add_sum_masked {k : ℕ} (A H : Matrix (Fin k) (Fin k) ℝ) :
    (A + H).det =
      ∑ s : Finset (Fin k), ∑ t : {t : Finset (Fin k) // t.card = s.card},
        (cofactorMasked s t.val A H).det := by
  classical
  simp only [det_apply']
  have hprod (σ : Equiv.Perm (Fin k)) :
      (∏ j, (A + H) (σ j) j) =
        ∑ s : Finset (Fin k), ∏ j, if j ∈ s then A (σ j) j else H (σ j) j := by
    simp only [Matrix.add_apply, Finset.prod_add, Finset.powerset_univ, Finset.prod_ite,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let image : {t : Finset (Fin k) // t.card = s.card} :=
    ⟨s.map σ.toEmbedding, Finset.card_map _⟩
  have himage (j : Fin k) : σ j ∈ image.val ↔ j ∈ s := by
    simp [image]
  rw [Finset.sum_eq_single image]
  · congr 1
    exact Finset.prod_congr rfl fun j _ => by simp [cofactorMasked, himage j]
  · intro t _ ht
    have hex : ∃ j, ¬ (σ j ∈ t.val ↔ j ∈ s) := by
      by_contra! h
      apply ht
      apply Subtype.ext
      ext i
      simpa only [Equiv.apply_symm_apply] using (h (σ.symm i)).trans (himage (σ.symm i)).symm
    obtain ⟨j, hj⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cofactorMasked, hj]), mul_zero]
  · simp

private noncomputable def cofactorShuffle {k r q : ℕ} (s : Finset (Fin k))
    (hs : s.card = r) (hc : (sᶜ : Finset (Fin k)).card = q) : Fin r ⊕ Fin q ≃ Fin k :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv ((sᶜ : Finset (Fin k)).orderIsoOfFin hc).toEquiv).trans
    ((Equiv.sumCongr (Equiv.refl s) (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ s)))

private theorem cofactorShuffle_inl {k r q : ℕ} (s : Finset (Fin k))
    (hs : s.card = r) (hc : (sᶜ : Finset (Fin k)).card = q) (i : Fin r) :
    cofactorShuffle s hs hc (Sum.inl i) = cofactorEmbedding s hs i := rfl

private theorem cofactorShuffle_inr {k r q : ℕ} (s : Finset (Fin k))
    (hs : s.card = r) (hc : (sᶜ : Finset (Fin k)).card = q) (i : Fin q) :
    cofactorShuffle s hs hc (Sum.inr i) = cofactorEmbedding sᶜ hc i := rfl

private theorem cofactorEmbedding_mem {k r : ℕ} (s : Finset (Fin k)) (h : s.card = r)
    (i : Fin r) : cofactorEmbedding s h i ∈ s :=
  (s.orderIsoOfFin h i).property

private theorem cofactor_compl_card_eq {k : ℕ} {s t : Finset (Fin k)}
    (h : t.card = s.card) : (tᶜ : Finset (Fin k)).card = (sᶜ : Finset (Fin k)).card := by
  simp only [Finset.card_compl, h]

private noncomputable def cofactorPerm {k : ℕ} (s t : Finset (Fin k)) (h : t.card = s.card) :
    Equiv.Perm (Fin k) :=
  (cofactorShuffle s rfl rfl).symm.trans (cofactorShuffle t h (cofactor_compl_card_eq h))

/-- The coefficient of the selected random minor is the complementary minor of the fixed
matrix times the sign of the permutation taking the column shuffle to the row shuffle. -/
noncomputable def cofactorCoefficient {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ)
    (s t : Finset (Fin k)) (h : t.card = s.card) : ℝ :=
  (Equiv.Perm.sign (cofactorPerm s t h) : ℝ) *
    (H.submatrix (cofactorEmbedding tᶜ (cofactor_compl_card_eq h))
      (cofactorEmbedding sᶜ rfl)).det

private theorem cofactor_masked_det {k : ℕ} (A H : Matrix (Fin k) (Fin k) ℝ)
    (s t : Finset (Fin k)) (h : t.card = s.card) :
    (cofactorMasked s t A H).det =
      cofactorCoefficient H s t h *
        (A.submatrix (cofactorEmbedding t h) (cofactorEmbedding s rfl)).det := by
  let e := cofactorShuffle s rfl rfl
  let f := cofactorShuffle t h (cofactor_compl_card_eq h)
  let M := cofactorMasked s t A H
  have hblocks :
      M.submatrix f e =
        Matrix.fromBlocks (A.submatrix (cofactorEmbedding t h) (cofactorEmbedding s rfl))
          0 0 (H.submatrix (cofactorEmbedding tᶜ (cofactor_compl_card_eq h))
            (cofactorEmbedding sᶜ rfl)) := by
    ext (i | i) (j | j) <;>
      simp [M, e, f, cofactorMasked, cofactorShuffle_inl, cofactorShuffle_inr,
        cofactorEmbedding_mem, Finset.mem_compl.mp (cofactorEmbedding_mem _ _ _)]
  have hreindex :
      (M.submatrix f e).det = (Equiv.Perm.sign (cofactorPerm s t h) : ℝ) * M.det := by
    calc
      (M.submatrix f e).det = ((M.submatrix (cofactorPerm s t h) id).submatrix e e).det := by
        congr 1
        ext i j
        simp [e, f, cofactorPerm]
      _ = (M.submatrix (cofactorPerm s t h) id).det :=
        Matrix.det_submatrix_equiv_self e _
      _ = _ := Matrix.det_permute _ _
  have hsign : (Equiv.Perm.sign (cofactorPerm s t h) : ℝ) *
      (Equiv.Perm.sign (cofactorPerm s t h) : ℝ) = 1 := by
    norm_cast
    exact congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self _)
  have hdet := Matrix.det_fromBlocks_zero₂₁
    (A.submatrix (cofactorEmbedding t h) (cofactorEmbedding s rfl))
    (0 : Matrix (Fin s.card) (Fin (sᶜ : Finset (Fin k)).card) ℝ)
    (H.submatrix (cofactorEmbedding tᶜ (cofactor_compl_card_eq h)) (cofactorEmbedding sᶜ rfl))
  change M.det = _
  calc
    M.det = _ * (_ * M.det) := by rw [← mul_assoc, hsign, one_mul]
    _ = _ := by
      rw [← hreindex, hblocks, hdet, cofactorCoefficient, mul_comm _ (H.submatrix _ _).det,
        ← mul_assoc]

/-- Expanding by the columns contributed by the first matrix and their image rows gives
its square minors with signed complementary minors of the second matrix as coefficients. -/
theorem det_add_eq_sum_complementary_minors {k : ℕ} (A H : Matrix (Fin k) (Fin k) ℝ) :
    (A + H).det =
      ∑ s : Finset (Fin k), ∑ t : {t : Finset (Fin k) // t.card = s.card},
        cofactorCoefficient H s t.val t.property *
          (A.submatrix (cofactorEmbedding t.val t.property) (cofactorEmbedding s rfl)).det := by
  rw [cofactor_det_add_sum_masked]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  exact cofactor_masked_det A H s t.val t.property

-- In dimension two, the minor at row 0 and column 1 has a negative coefficient
-- when the complementary entry is 1.
private theorem cofactor_off_diagonal_two :
    cofactorCoefficient (of fun (_ _ : Fin 2) => (1 : ℝ)) {1} {0} (by simp) = -1 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := of fun _ _ => 1
  have hexpand := cofactor_masked_det J J {1} {0} (by simp)
  have hminor : (J.submatrix (cofactorEmbedding {0} (by simp : ({0} : Finset (Fin 2)).card =
      ({1} : Finset (Fin 2)).card)) (cofactorEmbedding {1} rfl)).det = 1 := by
    change (Matrix.of (fun (_ _ : Fin 1) => (1 : ℝ))).det = 1
    exact Matrix.det_fin_one _
  rw [hminor, mul_one] at hexpand
  change cofactorCoefficient J _ _ _ = _
  rw [← hexpand, Matrix.det_fin_two]
  norm_num [cofactorMasked, J]

end FPPFluctuations.Landscape.Transition
