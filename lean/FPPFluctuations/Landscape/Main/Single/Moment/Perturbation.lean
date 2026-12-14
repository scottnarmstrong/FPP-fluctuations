module

public import FPPFluctuations.Landscape.Main.Single.Moment.Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Single.Moment.Holder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.Notation
import Mathlib.Tactic.Ring

/-!
Quantitative continuity of the joint cumulant in finite moments, as used in ls:363.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private theorem single_block_abs_integral_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (X Y : Fin n → Ω → ℝ) (K δ : ℝ≥0)
    (hX : ∀ i, MemLp (X i) (n : ℝ≥0∞) P ∧ eLpNorm (X i) (n : ℝ≥0∞) P ≤ K)
    (hY : ∀ i, MemLp (Y i) (n : ℝ≥0∞) P ∧ eLpNorm (Y i) (n : ℝ≥0∞) P ≤ K)
    (hδ : ∀ i, eLpNorm (fun w => X i w - Y i w) (n : ℝ≥0∞) P ≤ δ) :
    |(∫ w, ∏ i ∈ I, X i w ∂P) - (∫ w, ∏ i ∈ I, Y i w ∂P)| ≤
      (I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (I.card - 1)) := by
  calc
    _ ≤ ∑ _i ∈ I, (δ : ℝ) * (K : ℝ) ^ (I.card - 1) := by
      apply single_abs_sub_le_sum_coordinate_bounds I
        (fun Z : Fin n → Ω → ℝ => ∫ w, ∏ i ∈ I, Z i w ∂P) X Y
      · intro i hi Z hZ
        apply single_block_abs_integral_update_sub_le P hn I Z hi (X i) (Y i) K δ
          _ (hX i).1 (hY i).1 (hδ i)
        intro j _
        rcases hZ j with hj | hj
        · rw [hj]
          exact hX j
        · rw [hj]
          exact hY j
      · intro Z W hZW
        exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
          Finset.prod_congr rfl fun i hi => congrFun (hZW i hi) w)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem single_abs_partition_product_sub_le {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (x y : Finset (Fin n) → ℝ)
    (K δ : ℝ≥0)
    (hx : ∀ I ∈ π.parts, |x I| ≤ (K : ℝ) ^ I.card)
    (hy : ∀ I ∈ π.parts, |y I| ≤ (K : ℝ) ^ I.card)
    (hδ : ∀ I ∈ π.parts, |x I - y I| ≤ (I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (I.card - 1))) :
    |(∏ I ∈ π.parts, x I) - ∏ I ∈ π.parts, y I| ≤
      (n : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1)) := by
  classical
  calc
    _ ≤ ∑ I ∈ π.parts, (I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1)) := by
      apply single_abs_sub_le_sum_coordinate_bounds π.parts (fun z => ∏ I ∈ π.parts, z I) x y
      · intro I hI z hz
        have hcard := single_cumulant_sum_block_cards π
        rw [← Finset.sum_erase_add _ _ hI] at hcard
        have hIpos : 0 < I.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hI)
        have hexp : I.card - 1 + (∑ J ∈ π.parts.erase I, J.card) = n - 1 := by omega
        have hzprod : |∏ J ∈ π.parts.erase I, z J| ≤
            (K : ℝ) ^ (∑ J ∈ π.parts.erase I, J.card) := by
          rw [← Real.norm_eq_abs, norm_prod, ← Finset.prod_pow_eq_pow_sum]
          simp only [Real.norm_eq_abs]
          apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro J hJ
          rcases hz J with h | h
          · rw [h]
            exact hx J (Finset.mem_of_mem_erase hJ)
          · rw [h]
            exact hy J (Finset.mem_of_mem_erase hJ)
        simp only [single_prod_update_eq_mul_prod_erase π.parts z hI, ← sub_mul, abs_mul]
        calc
          _ ≤ ((I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (I.card - 1))) *
              (K : ℝ) ^ (∑ J ∈ π.parts.erase I, J.card) :=
            mul_le_mul (hδ I hI) hzprod (abs_nonneg _) (by positivity)
          _ = _ := by rw [← hexp, pow_add]; ring
      · intro z w hzw
        exact Finset.prod_congr rfl hzw
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, single_cumulant_sum_block_cards π]

private noncomputable def singlePartitionWeight {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : ℝ :=
  (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)

theorem single_cumulant_polynomial_perturbation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    ∃ C > (0 : ℝ), ∀ (X Y : Fin n → Ω → ℝ) (M δ : ℝ≥0),
      (∀ i, MemLp (X i) (n : ℝ≥0∞) P ∧ MemLp (Y i) (n : ℝ≥0∞) P ∧
        eLpNorm (X i) (n : ℝ≥0∞) P ≤ M ∧ eLpNorm (Y i) (n : ℝ≥0∞) P ≤ M ∧
        eLpNorm (fun w => X i w - Y i w) (n : ℝ≥0∞) P ≤ δ) →
      |singleCumulantPolynomial (fun I => ∫ w, ∏ i ∈ I, X i w ∂P) -
        singleCumulantPolynomial (fun I => ∫ w, ∏ i ∈ I, Y i w ∂P)| ≤
        C * max 1 (M : ℝ) ^ (n - 1) * δ := by
  classical
  let S := ∑ π : Finpartition (Finset.univ : Finset (Fin n)), |singlePartitionWeight π|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + S * n, by positivity, ?_⟩
  intro X Y M δ hXY
  let K : ℝ≥0 := max 1 M
  have hK : (K : ℝ) = max 1 (M : ℝ) := by simp [K]
  have hMK : (M : ℝ≥0∞) ≤ K := ENNReal.coe_le_coe.mpr (le_max_right 1 M)
  have hX (i) := And.intro (hXY i).1 ((hXY i).2.2.1.trans hMK)
  have hY (i) := And.intro (hXY i).2.1 ((hXY i).2.2.2.1.trans hMK)
  let x (I : Finset (Fin n)) := ∫ w, ∏ i ∈ I, X i w ∂P
  let y (I : Finset (Fin n)) := ∫ w, ∏ i ∈ I, Y i w ∂P
  have hx (I) : |x I| ≤ (K : ℝ) ^ I.card := by
    simpa only [Finset.prod_const] using
      (single_block_integrable_and_abs_integral_le P hn I X (fun _ => K)
        (fun i _ => (hX i).1) (fun i _ => (hX i).2)).2
  have hy (I) : |y I| ≤ (K : ℝ) ^ I.card := by
    simpa only [Finset.prod_const] using
      (single_block_integrable_and_abs_integral_le P hn I Y (fun _ => K)
        (fun i _ => (hY i).1) (fun i _ => (hY i).2)).2
  change |(∑ π : Finpartition (Finset.univ : Finset (Fin n)),
    singlePartitionWeight π * ∏ I ∈ π.parts, x I) -
    (∑ π : Finpartition (Finset.univ : Finset (Fin n)),
    singlePartitionWeight π * ∏ I ∈ π.parts, y I)| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        |singlePartitionWeight π * ((∏ I ∈ π.parts, x I) - ∏ I ∈ π.parts, y I)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        |singlePartitionWeight π| * ((n : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1))) := by
      apply Finset.sum_le_sum
      intro π _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (single_abs_partition_product_sub_le π x y K δ
          (fun I _ => hx I) (fun I _ => hy I) (fun I _ =>
            single_block_abs_integral_sub_le P hn I X Y K δ hX hY
              (fun i => (hXY i).2.2.2.2)))
        (abs_nonneg _)
    _ = S * n * (K : ℝ) ^ (n - 1) * δ := by
      rw [← Finset.sum_mul]
      change S * ((n : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1))) = _
      ring
    _ ≤ (1 + S * n) * max 1 (M : ℝ) ^ (n - 1) * δ := by
      rw [← hK]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
        δ.coe_nonneg

/-- The cumulant polynomial of mixed moments is linear in each random variable. -/
theorem single_cumulant_polynomial_update_linear {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (Z : Fin n → Ω → ℝ) (i : Fin n) (u v : Ω → ℝ) (a b : ℝ)
    (hZ : ∀ j, MemLp (Z j) (n : ℝ≥0∞) P)
    (hu : MemLp u (n : ℝ≥0∞) P) (hv : MemLp v (n : ℝ≥0∞) P) :
    singleCumulantPolynomial
        (fun I => ∫ w, ∏ j ∈ I, Function.update Z i (fun q => a * u q + b * v q) j w ∂P) =
      a * singleCumulantPolynomial (fun I => ∫ w, ∏ j ∈ I, Function.update Z i u j w ∂P) +
      b * singleCumulantPolynomial (fun I => ∫ w, ∏ j ∈ I, Function.update Z i v j w ∂P) := by
  classical
  have hint (I : Finset (Fin n)) (f : Ω → ℝ) (hf : MemLp f (n : ℝ≥0∞) P) :
      Integrable (fun w => ∏ j ∈ I, Function.update Z i f j w) P := by
    have hm (j : Fin n) : MemLp (Function.update Z i f j) (n : ℝ≥0∞) P := by
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hf
      · simpa only [Function.update_of_ne hj] using hZ j
    exact (single_block_integrable_and_abs_integral_le P hn I (Function.update Z i f)
      (fun j => (eLpNorm (Function.update Z i f j) (n : ℝ≥0∞) P).toNNReal)
      (fun j _ => hm j) (fun j _ => by rw [ENNReal.coe_toNNReal (hm j).ne])).1
  let m (f : Ω → ℝ) (I : Finset (Fin n)) := ∫ w, ∏ j ∈ I, Function.update Z i f j w ∂P
  let f : Ω → ℝ := fun w => a * u w + b * v w
  have hlin (I : Finset (Fin n)) (hi : i ∈ I) : m f I = a * m u I + b * m v I := by
    calc
      _ = ∫ w, a * (∏ j ∈ I, Function.update Z i u j w) +
          b * (∏ j ∈ I, Function.update Z i v j w) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun w => by
          simp only [single_block_prod_update I Z hi, f]
          ring
      _ = _ := by
        rw [integral_add ((hint I u hu).const_mul a) ((hint I v hv).const_mul b),
          integral_const_mul, integral_const_mul]
  change singleCumulantPolynomial (m f) =
    a * singleCumulantPolynomial (m u) + b * singleCumulantPolynomial (m v)
  unfold singleCumulantPolynomial
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  obtain ⟨I, ⟨hI, hi⟩, huniq⟩ := single_cumulant_exists_unique_block π i
  let q := ∏ J ∈ π.parts.erase I, ∫ w, ∏ j ∈ J, Z j w ∂P
  have hfactor (g : Ω → ℝ) : (∏ J ∈ π.parts, m g J) = m g I * q := by
    rw [← π.parts.mul_prod_erase (m g) hI]
    congr 1
    apply Finset.prod_congr rfl
    intro J hJ
    have hiJ : i ∉ J := fun hij =>
      (Finset.ne_of_mem_erase hJ) (huniq J ⟨Finset.mem_of_mem_erase hJ, hij⟩)
    exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
      Finset.prod_congr rfl fun j hj =>
        congrFun (Function.update_of_ne (ne_of_mem_of_not_mem hj hiJ) g Z) w)
  rw [hfactor, hfactor, hfactor, hlin I hi]
  ring

end FPPFluctuations.Landscape.Single
