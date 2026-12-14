module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scale comparisons for the floored rectangle size in ls:940–945. -/

public section

namespace FPPFluctuations.Landscape.Lattice

theorem km4_cover_third_pow {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem km4_cover_third_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  norm_num

/-- The floored size is at least half the unfloored size and at least one. -/
theorem km4_cover_floor_bounds {s k : ℝ} (hk : 0 < k) (hs : 2 * k ≤ s) :
    let m : ℝ := (⌊s / k⌋₊ : ℕ)
    1 ≤ m ∧ m * k ≤ s ∧ s ≤ 2 * k * m := by
  dsimp only
  have htwo : 2 ≤ s / k := (le_div_iff₀ hk).2 (by linarith only [hs])
  have hm : 1 ≤ (⌊s / k⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (s / k), htwo]
  refine ⟨hm, (le_div_iff₀ hk).1 (Nat.floor_le (by linarith only [htwo])), ?_⟩
  have hb : s / k ≤ 2 * (⌊s / k⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one (s / k), hm]
  have h := (div_le_iff₀ hk).1 hb
  calc
    s ≤ (2 * (⌊s / k⌋₊ : ℝ)) * k := h
    _ = 2 * k * (⌊s / k⌋₊ : ℝ) := by ring

/-- Cube-root comparisons in the two directions needed for the threshold and rectangle count. -/
theorem km4_cover_root_bounds {m k s r K q : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q)
    (hr₃ : r ^ 3 = m) (hK₃ : K ^ 3 = k) (hq₃ : q ^ 3 = s)
    (hmk : m * k ≤ s) (hsm : s ≤ 2 * k * m) :
    r * K ≤ q ∧ q ≤ 2 * (r * K) := by
  have hrK : 0 ≤ r * K := (mul_pos hr hK).le
  constructor
  · apply (pow_le_pow_iff_left₀ hrK hq.le (by decide : (3 : ℕ) ≠ 0)).1
    rwa [mul_pow, hr₃, hK₃, hq₃]
  · apply (pow_le_pow_iff_left₀ hq.le (mul_nonneg (by norm_num) hrK)
      (by decide : (3 : ℕ) ≠ 0)).1
    rw [mul_pow, mul_pow r K, hr₃, hK₃, hq₃]
    calc
      s ≤ 2 * k * m := hsm
      _ = 2 * (m * k) := by ring
      _ ≤ (2 : ℝ) ^ 3 * (m * k) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by rw [← hr₃, ← hK₃, ← mul_pow]; positivity)

/-- Rescaling increases the positive term and decreases the magnitude of the deducted term. -/
theorem km4_cover_threshold_le {r K q d z A H c₀ C₀ c C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hd : 0 ≤ d)
    (hA : 0 < A) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hrK : r * K ≤ q) (hz : z ≤ 2 * K ^ 3)
    (hC : 3 * C₀ ≤ H * C) (hc : H * c ≤ c₀ * A) :
    C₀ * (K ^ 3 + z) * r - c₀ * (A * q ^ 2 * d) / r ≤
      H * q * (C * K ^ 2 - c * K * d) := by
  rw [mul_sub]
  apply sub_le_sub
  · calc
      C₀ * (K ^ 3 + z) * r ≤ C₀ * (3 * K ^ 3) * r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hz]) hC₀.le) hr.le
      _ = (3 * C₀) * (r * K) * K ^ 2 := by ring
      _ ≤ (3 * C₀) * q * K ^ 2 := by gcongr
      _ ≤ (H * C) * q * K ^ 2 := by gcongr
      _ = H * q * (C * K ^ 2) := by ring
  · apply (le_div_iff₀ hr).2
    have hcA : 0 ≤ c₀ * A := (mul_pos hc₀ hA).le
    calc
      H * q * (c * K * d) * r = (H * c) * (r * K) * (q * d) := by ring
      _ ≤ (c₀ * A) * (r * K) * (q * d) := by gcongr
      _ ≤ (c₀ * A) * q * (q * d) := by gcongr
      _ = c₀ * (A * q ^ 2 * d) := by ring

end FPPFluctuations.Landscape.Lattice
