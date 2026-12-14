module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Group.Abs

/-!
The partition polynomial used for the mixed cumulants in ls:326 and ls:363.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Single

/-- The finite partition polynomial for a joint cumulant (ls:326 and 363). -/
noncomputable def singleCumulantPolynomial {n : ℕ} (moment : Finset (Fin n) → ℝ) : ℝ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
    (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
      ∏ I ∈ P.parts, moment I

/-- Every variable occurs in exactly one block of a partition term. -/
theorem single_cumulant_exists_unique_block {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    ∃! I, I ∈ π.parts ∧ i ∈ I :=
  π.existsUnique_mem (Finset.mem_univ i)

/-- The total number of entries in the blocks is the cumulant degree. -/
theorem single_cumulant_sum_block_cards {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    ∑ I ∈ π.parts, I.card = n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using π.sum_card_parts

/-- Splitting off the updated coordinate isolates its value as a single factor. -/
theorem single_prod_update_eq_mul_prod_erase {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    (s : Finset ι) (z : ι → R) {i : ι} (hi : i ∈ s) (a : R) :
    (∏ j ∈ s, Function.update z i a j) = a * ∏ j ∈ s.erase i, z j := by
  rw [← s.mul_prod_erase (Function.update z i a) hi, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

/-- Telescope a function of finitely many coordinates, changing one coordinate at a time. -/
theorem single_abs_sub_le_sum_coordinate_bounds {ι α : Type*} [DecidableEq ι]
    (s : Finset ι) (F : (ι → α) → ℝ) (x y : ι → α) (bound : ι → ℝ)
    (hstep : ∀ i ∈ s, ∀ z : ι → α, (∀ j, z j = x j ∨ z j = y j) →
      |F (Function.update z i (x i)) - F (Function.update z i (y i))| ≤ bound i)
    (hcongr : ∀ z z' : ι → α, (∀ i ∈ s, z i = z' i) → F z = F z') :
    |F x - F y| ≤ ∑ i ∈ s, bound i := by
  let mix (t : Finset ι) (i : ι) := if i ∈ t then x i else y i
  have hmix : ∀ t ⊆ s, |F (mix t) - F y| ≤ ∑ i ∈ t, bound i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [mix]
    | @insert i t hi ih =>
      intro hts
      have hxy (j : ι) : mix t j = x j ∨ mix t j = y j := by
        by_cases hj : j ∈ t
        · exact Or.inl (ite_eq_left hj)
        · exact Or.inr (ite_eq_right hj)
      have hx : Function.update (mix t) i (x i) = mix (insert i t) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix]
        · simp [mix, Finset.mem_insert, hj]
      have hy : Function.update (mix t) i (y i) = mix t := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix, hi]
        · exact Function.update_of_ne hj _ _
      have h := hstep i (hts (Finset.mem_insert_self i t)) (mix t) hxy
      rw [hx, hy] at h
      rw [Finset.sum_insert hi]
      exact (abs_sub_le (F (mix (insert i t))) (F (mix t)) (F y)).trans
        (add_le_add h (ih (Finset.Subset.trans (Finset.subset_insert i t) hts)))
  rw [hcongr x (mix s) (fun i hi => (ite_eq_left hi).symm)]
  exact hmix s (fun _ hi => hi)

end FPPFluctuations.Landscape.Single
