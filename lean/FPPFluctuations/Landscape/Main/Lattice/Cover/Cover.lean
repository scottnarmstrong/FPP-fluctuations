module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rectangle counts and the exponential union bound in ls:940. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory Set
open scoped ENNReal

/-- Enough intervals to cover each coordinate, with total count of order (k^{5/3}). -/
theorem km4_cover_mesh_counts {k : ℕ} {m s r q K A B : ℝ} (hk : 1 ≤ k)
    (hm : 0 < m) (hr : 0 < r) (hq : 0 < q) (hK : 1 ≤ K)
    (hA : 0 < A) (hAB : A ≤ B) (hs : s ≤ 2 * (k : ℝ) * m)
    (hqr : q ≤ 2 * (r * K)) :
    ∃ J L : ℕ, s < J * m ∧ A * q ^ 2 < L * r ^ 2 ∧
      (J : ℝ) * L ≤ 3 * (4 * B + 1) * (k : ℝ) * K ^ 2 := by
  let J := 2 * k + 1
  let L := ⌊4 * B * K ^ 2⌋₊ + 1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : 0 < B := hA.trans_le hAB
  have hK₂ : 1 ≤ K ^ 2 := by nlinarith only [hK, sq_nonneg (K - 1)]
  have hJ : (J : ℝ) = 2 * (k : ℝ) + 1 := by simp [J]
  have hL : (L : ℝ) = (⌊4 * B * K ^ 2⌋₊ : ℝ) + 1 := by simp [L]
  refine ⟨J, L, ?_, ?_, ?_⟩
  · rw [hJ]
    exact hs.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) hm)
  · calc
      A * q ^ 2 ≤ B * (2 * (r * K)) ^ 2 := by gcongr
      _ = (4 * B * K ^ 2) * r ^ 2 := by ring
      _ < L * r ^ 2 := by
        apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos hr)
        simpa only [hL] using Nat.lt_floor_add_one (4 * B * K ^ 2)
  · have hJ' : (J : ℝ) ≤ 3 * (k : ℝ) := by linarith only [hJ, hk']
    have hL' : (L : ℝ) ≤ (4 * B + 1) * K ^ 2 := by
      have h := Nat.floor_le (show 0 ≤ 4 * B * K ^ 2 by positivity)
      rw [hL]
      linarith only [h, hK₂]
    calc
      (J : ℝ) * L ≤ (3 * (k : ℝ)) * ((4 * B + 1) * K ^ 2) := by gcongr
      _ = 3 * (4 * B + 1) * (k : ℝ) * K ^ 2 := by ring

/-- A finite product cover costs one copy of the tail estimate per rectangle. -/
theorem km4_cover_product_measure {α : Type*} [MeasurableSpace α] (P : Measure α)
    {J L : ℕ} {A : Set α} (B : Fin J × Fin L → Set α) {p : ℝ}
    (hAB : A ⊆ ⋃ i, B i) (hB : ∀ i, P (B i) ≤ ENNReal.ofReal p) :
    P A ≤ ENNReal.ofReal ((J : ℝ) * L * p) := by
  calc
    P A ≤ P (⋃ i, B i) := measure_mono hAB
    _ ≤ ∑ i, P (B i) := measure_iUnion_fintype_le P B
    _ ≤ ∑ _i : Fin J × Fin L, ENNReal.ofReal p := Finset.sum_le_sum fun i _ => hB i
    _ = ENNReal.ofReal ((J : ℝ) * L * p) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      simp only [nsmul_eq_mul, Nat.cast_mul]

/-- Absorb the rectangle count into the exponential using (k^{5/3} le k^2). -/
theorem km4_cover_absorb {k K D ρ : ℝ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hK₃ : K ^ 3 = k) (hD : 0 < D) (hρ : 0 < ρ) :
    D * k * K ^ 2 * Real.exp (-(ρ * k)) ≤
      (2 * D / (ρ / 2) ^ 2) * Real.exp (-(ρ / 2 * k)) := by
  have hK₂ : K ^ 2 ≤ k := by
    rw [← hK₃, pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg K) hK
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hhalf : 0 < ρ / 2 := by positivity
  have hexp := Real.quadratic_le_exp_of_nonneg (mul_nonneg hhalf.le hk₀)
  have he : k ^ 2 ≤ (2 / (ρ / 2) ^ 2) * Real.exp (ρ / 2 * k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hhalf)]
    nlinarith only [hexp, mul_nonneg hhalf.le hk₀]
  calc
    D * k * K ^ 2 * Real.exp (-(ρ * k)) ≤ D * (k * k) * Real.exp (-(ρ * k)) := by
      rw [← mul_assoc]
      gcongr
    _ = D * k ^ 2 * Real.exp (-(ρ * k)) := by ring
    _ ≤ D * ((2 / (ρ / 2) ^ 2) * Real.exp (ρ / 2 * k)) * Real.exp (-(ρ * k)) := by
      gcongr
    _ = (2 * D / (ρ / 2) ^ 2) * Real.exp (-(ρ / 2 * k)) := by
      rw [← mul_assoc D, mul_assoc (D * _), ← Real.exp_add]
      rw [show ρ / 2 * k + -(ρ * k) = -(ρ / 2 * k) by ring]
      ring

end FPPFluctuations.Landscape.Lattice
