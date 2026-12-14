module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Single.Moment.Polynomial
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Finite-product Hölder for the block moments in the cumulant polynomial.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private theorem single_eLpNorm_one_univ_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (hn : 0 < n) (Z : Fin n → Ω → ℝ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) P) :
    eLpNorm (fun w => ∏ i, Z i w) 1 P ≤ ∏ i, eLpNorm (Z i) (n : ℝ≥0∞) P := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnE : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_one_div,
      div_self hnR]
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := P) (Finset.univ : Finset (Fin n))
    (f := fun i w => ‖Z i w‖ₑ ^ (n : ℝ))
    (fun i _ => (hZ i).enorm.pow_const _)
    (p := fun _ => 1 / (n : ℝ)) hsum (fun _ _ => by positivity)
  have he : ∀ i, eLpNorm (Z i) (n : ℝ≥0∞) P =
      (∫⁻ w, ‖Z i w‖ₑ ^ (n : ℝ) ∂P) ^ (1 / (n : ℝ)) := by
    intro i
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hnE (ENNReal.natCast_ne_top n) (hZ i),
      ENNReal.toReal_natCast]
  rw [eLpNorm_one_eq_lintegral_enorm
    (Finset.univ.aestronglyMeasurable_fun_prod (fun i _ => hZ i))]
  simp_rw [he, ← ENNReal.rpow_mul, ← div_eq_mul_one_div, div_self hnR, ENNReal.rpow_one] at h ⊢
  have hprod (w : Ω) : ‖∏ i, Z i w‖ₑ = ∏ i, ‖Z i w‖ₑ := by
    let enormMap : ℝ →* ℝ≥0∞ := ⟨⟨fun z => ‖z‖ₑ, enorm_one⟩, enorm_mul⟩
    exact map_prod enormMap (fun i => Z i w) Finset.univ
  simpa only [hprod] using h

/-- A product over a block is integrable, with moment bounded by the product of the
individual Lⁿ bounds. The unused indices are filled by the constant one. -/
theorem single_block_integrable_and_abs_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (Z : Fin n → Ω → ℝ) (L : Fin n → ℝ≥0)
    (hZ : ∀ i ∈ I, MemLp (Z i) (n : ℝ≥0∞) P)
    (hL : ∀ i ∈ I, eLpNorm (Z i) (n : ℝ≥0∞) P ≤ L i) :
    Integrable (fun w => ∏ i ∈ I, Z i w) P ∧
      |∫ w, ∏ i ∈ I, Z i w ∂P| ≤ ∏ i ∈ I, (L i : ℝ) := by
  classical
  let W (i : Fin n) : Ω → ℝ := if i ∈ I then Z i else fun _ => 1
  have hW (i : Fin n) : AEStronglyMeasurable (W i) P := by
    by_cases hi : i ∈ I
    · simpa only [W, ite_eq_left hi] using (hZ i hi).aestronglyMeasurable
    · simpa only [W, ite_eq_right hi] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (1 : ℝ)) P)
  have hprod (w : Ω) : (∏ i, W i w) = ∏ i ∈ I, Z i w := by
    symm
    apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ I)
    · intro i hi
      simp only [W, ite_eq_right (Finset.mem_sdiff.mp hi).2]
    · intro i hi
      simp only [W, ite_eq_left hi]
  have hnormprod :
      (∏ i, eLpNorm (W i) (n : ℝ≥0∞) P) = ∏ i ∈ I, eLpNorm (Z i) (n : ℝ≥0∞) P := by
    symm
    apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ I)
    · intro i hi
      have hnE : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [W, ite_eq_right (Finset.mem_sdiff.mp hi).2]
      rw [eLpNorm_const' 1 hnE (ENNReal.natCast_ne_top n)]
      simp
    · intro i hi
      simp only [W, ite_eq_left hi]
  have h := single_eLpNorm_one_univ_prod P hn W hW
  simp_rw [hprod, hnormprod] at h
  have hbound := h.trans (Finset.prod_le_prod hL)
  have hfinite : (∏ i ∈ I, (L i : ℝ≥0∞)) ≠ ∞ := by
    rw [← ENNReal.ofNNReal_finsetProd]
    exact ENNReal.coe_ne_top
  have hm := I.aestronglyMeasurable_fun_prod (fun i hi => (hZ i hi).aestronglyMeasurable)
  have hmem : MemLp (fun w => ∏ i ∈ I, Z i w) 1 P :=
    hbound.trans_lt hfinite.lt_top
  refine ⟨memLp_one_iff_integrable.mp hmem, ?_⟩
  have hnorm := enorm_integral_le_lintegral_enorm (μ := P) (fun w => ∏ i ∈ I, Z i w)
  rw [← eLpNorm_one_eq_lintegral_enorm hm] at hnorm
  have hreal := ENNReal.toReal_mono hfinite (hnorm.trans hbound)
  simpa only [enorm, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs, ENNReal.toReal_prod]
    using hreal

/-- Splitting off one coordinate in a block separates its value from the unchanged factors. -/
theorem single_block_prod_update {Ω : Type*} {n : ℕ} (I : Finset (Fin n))
    (Z : Fin n → Ω → ℝ) {i : Fin n} (hi : i ∈ I) (a : Ω → ℝ) (w : Ω) :
    (∏ j ∈ I, Function.update Z i a j w) = a w * ∏ j ∈ I.erase i, Z j w := by
  calc
    (∏ j ∈ I, Function.update Z i a j w) =
        ∏ j ∈ I, Function.update (fun k => Z k w) i (a w) j := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp
      · simp only [Function.update_of_ne hj]
    _ = _ := single_prod_update_eq_mul_prod_erase I _ hi _

/-- The block perturbation from one coordinate consumes a single Lⁿ difference bound. -/
theorem single_block_abs_integral_update_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (Z : Fin n → Ω → ℝ) {i : Fin n} (hi : i ∈ I)
    (a b : Ω → ℝ) (K δ : ℝ≥0)
    (hZ : ∀ j ∈ I.erase i, MemLp (Z j) (n : ℝ≥0∞) P ∧
      eLpNorm (Z j) (n : ℝ≥0∞) P ≤ K)
    (ha : MemLp a (n : ℝ≥0∞) P) (hb : MemLp b (n : ℝ≥0∞) P)
    (hδ : eLpNorm (fun w => a w - b w) (n : ℝ≥0∞) P ≤ δ) :
    |(∫ w, ∏ j ∈ I, Function.update Z i a j w ∂P) -
      (∫ w, ∏ j ∈ I, Function.update Z i b j w ∂P)| ≤
      (δ : ℝ) * (K : ℝ) ^ (I.card - 1) := by
  have hmem {v : Ω → ℝ} (hv : MemLp v (n : ℝ≥0∞) P) (j : Fin n) (hj : j ∈ I) :
      MemLp (Function.update Z i v j) (n : ℝ≥0∞) P := by
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hv
    · simpa only [Function.update_of_ne hji] using (hZ j (Finset.mem_erase.mpr ⟨hji, hj⟩)).1
  have hint {v : Ω → ℝ} (hv : MemLp v (n : ℝ≥0∞) P) :
      Integrable (fun w => ∏ j ∈ I, Function.update Z i v j w) P :=
    (single_block_integrable_and_abs_integral_le P hn I (Function.update Z i v)
      (fun j => (eLpNorm (Function.update Z i v j) (n : ℝ≥0∞) P).toNNReal)
      (hmem hv) (fun j hj => by
        rw [ENNReal.coe_toNNReal (hmem hv j hj).ne])).1
  let d : Ω → ℝ := fun w => a w - b w
  let L : Fin n → ℝ≥0 := Function.update (fun _ => K) i δ
  have hnorm (j : Fin n) (hj : j ∈ I) :
      eLpNorm (Function.update Z i d j) (n : ℝ≥0∞) P ≤ L j := by
    by_cases hji : j = i
    · subst j
      simpa only [L, Function.update_self] using hδ
    · simpa only [L, Function.update_of_ne hji] using
        (hZ j (Finset.mem_erase.mpr ⟨hji, hj⟩)).2
  have h := (single_block_integrable_and_abs_integral_le P hn I (Function.update Z i d) L
    (hmem (ha.sub hb)) hnorm).2
  have hL : (∏ j ∈ I, (L j : ℝ)) = (δ : ℝ) * (K : ℝ) ^ (I.card - 1) := by
    rw [← I.mul_prod_erase (fun j => (L j : ℝ)) hi]
    simp only [L, Function.update_self]
    congr 1
    rw [← Finset.card_erase_of_mem hi, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hL] at h
  rw [← integral_sub (hint ha) (hint hb)]
  convert h using 3 with w
  simp only [single_block_prod_update I Z hi, d, sub_mul]

end FPPFluctuations.Landscape.Single
