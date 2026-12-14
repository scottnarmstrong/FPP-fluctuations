module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scales for rounding the joining minimum to sites admissible for the native comparison
(pl:3231–3232). -/

public section

namespace FPPFluctuations.Landscape.Lattice

theorem km4_rounded_window_scales {n β W cw : ℝ} (hn : 1 ≤ n) (hβ : β ≤ 1) (hcw : 0 < cw)
    (hwidth : cw * n ^ (1 / 2 : ℝ) ≤ W) (hlim : 1 / cw ≤ n ^ (1 / 2 - β / 2))
    (hR : 1 ≤ n ^ (β / 8)) :
    let R := n ^ (β / 8)
    R ^ 4 = n ^ (β / 2) ∧ R ^ 8 = n ^ β ∧ R ^ 8 ≤ n ∧ R ≤ n ∧ R ^ 4 ≤ W := by
  let R := n ^ (β / 8)
  have hRn (a : ℕ) : R ^ a = n ^ ((β / 8) * (a : ℝ)) := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hn)]
  have hR₄ : R ^ 4 = n ^ (β / 2) := by
    rw [hRn, show β / 8 * (↑(4 : ℕ) : ℝ) = β / 2 by norm_num; ring]
  have hR₈ : R ^ 8 = n ^ β := by rw [hRn]; norm_num
  have hR₈n : R ^ 8 ≤ n := by
    rw [hR₈]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn hβ
  have hRₙ : R ≤ n := by
    have hh := pow_le_pow_right₀ hR (by norm_num : 1 ≤ 8)
    rw [pow_one] at hh
    exact hh.trans hR₈n
  refine ⟨hR₄, hR₈, hR₈n, hRₙ, ?_⟩
  rw [hR₄]
  have hh := (div_le_iff₀ hcw).mp hlim
  have hmul := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (zero_le_one.trans hn) (β / 2))
  rw [one_mul, mul_right_comm, ← Real.rpow_add (zero_lt_one.trans_le hn), sub_add_cancel] at hmul
  exact hmul.trans (by simpa only [mul_comm] using hwidth)

end FPPFluctuations.Landscape.Lattice
