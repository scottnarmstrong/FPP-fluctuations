module

public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! The nearest twentieth power is asymptotic to the original length (ls:876 and 990). -/

public section

open Filter
open scoped Topology

namespace FPPFluctuations.Landscape.Lattice

/-- The ratio of the rounded twentieth power to the original length tends to one. -/
theorem km4_nearest_power_ratio :
    Tendsto (fun n : ℕ+ => (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ 20 / (n : ℕ))
      atTop (𝓝 1) := by
  let k (n : ℕ+) : ℕ := max 1 ⌊((n : ℕ) : ℝ) ^ ((1 : ℝ) / 20)⌋₊
  have hn_pos (n : ℕ+) : 0 < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.2
  have hk_pos (n : ℕ+) : 0 < (k n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have bracket (n : ℕ+) :
      (k n : ℝ) ^ 20 ≤ (n : ℕ) ∧ ((n : ℕ) : ℝ) < ((k n : ℝ) + 1) ^ 20 := by
    let x := ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 20)
    have h_one : 1 ≤ x := by
      have hn_one : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.2
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hn_one (by norm_num : 0 ≤ (1 : ℝ) / 20)
    have h_floor : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 h_one
    have hk : k n = ⌊x⌋₊ := max_eq_right h_floor
    have hx_pow : x ^ (20 : ℕ) = (n : ℕ) := by
      dsimp [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hn_pos n).le]
      norm_num
    rw [hk, ← hx_pow]
    exact ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans h_one)) _,
      pow_lt_pow_left₀ (Nat.lt_floor_add_one x) (zero_le_one.trans h_one) (by decide)⟩
  have rounded_bounds (n : ℕ+) : k n ≤ (nearestPowerBase n : ℕ) ∧
      (nearestPowerBase n : ℕ) ≤ k n + 1 := by
    change k n ≤ (if (n : ℕ) - k n ^ 20 ≤ (k n + 1) ^ 20 - (n : ℕ)
      then k n else k n + 1) ∧
      (if (n : ℕ) - k n ^ 20 ≤ (k n + 1) ^ 20 - (n : ℕ)
      then k n else k n + 1) ≤ k n + 1
    split <;> omega
  have hk_nat_top : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.2 fun m => ⟨⟨m ^ 20 + 1, Nat.succ_pos _⟩, ?_⟩
    intro n hn
    by_contra! h
    have hmn : ((m : ℝ) ^ 20 + 1) ≤ (n : ℕ) := by
      exact_mod_cast (show m ^ 20 + 1 ≤ (n : ℕ) from hn)
    have hkm : (k n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (k n : ℝ) + 1) hkm 20
    linarith only [hmn, (bracket n).2, hpow]
  have hk_top : Tendsto (fun n : ℕ+ => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat_top
  have hinv : Tendsto (fun n : ℕ+ => (k n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hk_top
  have hadd : Tendsto (fun n : ℕ+ => 1 + (k n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hpow : Tendsto (fun n : ℕ+ => (1 + (k n : ℝ)⁻¹) ^ 20) atTop (𝓝 1) := by
    simpa only [one_pow] using hadd.pow 20
  have hadj : Tendsto (fun n : ℕ+ => ((k n : ℝ) + 1) ^ 20 / (k n : ℝ) ^ 20)
      atTop (𝓝 1) := by
    refine hpow.congr fun n => ?_
    rw [← div_pow, add_div, div_self (hk_pos n).ne', one_div]
  have hadj_inv : Tendsto (fun n : ℕ+ => (k n : ℝ) ^ 20 / ((k n : ℝ) + 1) ^ 20)
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hadj.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hadj_inv hadj ?_ ?_
  · intro n
    have hrounded : (k n : ℝ) ≤ ((nearestPowerBase n : ℕ) : ℝ) := by
      exact_mod_cast (rounded_bounds n).1
    calc
      (k n : ℝ) ^ 20 / ((k n : ℝ) + 1) ^ 20 ≤ (k n : ℝ) ^ 20 / (n : ℕ) :=
        div_le_div_of_nonneg_left (pow_nonneg (hk_pos n).le _) (hn_pos n) (bracket n).2.le
      _ ≤ _ := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hk_pos n).le hrounded _) (hn_pos n).le
  · intro n
    have hrounded : ((nearestPowerBase n : ℕ) : ℝ) ≤ (k n : ℝ) + 1 := by
      exact_mod_cast (rounded_bounds n).2
    calc
      _ ≤ ((k n : ℝ) + 1) ^ 20 / (n : ℕ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrounded _) (hn_pos n).le
      _ ≤ ((k n : ℝ) + 1) ^ 20 / (k n : ℝ) ^ 20 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos (hk_pos n) _) (bracket n).1

end FPPFluctuations.Landscape.Lattice
