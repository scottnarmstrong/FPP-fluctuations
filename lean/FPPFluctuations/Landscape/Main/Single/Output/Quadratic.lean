module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The deterministic quadratic bound in the output estimate (ls:237–242). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Single

/-- Absorb the logarithmic loss into the initial curvature and retain a positive
quadratic decay at the output point. -/
theorem exists_single_output_quadratic (b A S d : ℝ)
    (hb : 0 < b) (hA : 0 < A) (hS : 0 < S) (hd : 0 < d) :
    ∃ b' C : ℝ, 0 < b' ∧ 0 < C ∧
      ∀ v x y : ℝ, 0 ≤ v →
        -b * x ^ 2 + A * (v + Real.log (2 + |x| / S)) - d * |x - y| ^ 2 ≤
          C * (1 + v) - b' * y ^ 2 := by
  let L := A / S
  let R := 2 * L / b
  let m := min (b / 2) d
  have hL : 0 < L := div_pos hA hS
  have hR : 0 < R := div_pos (mul_pos (by norm_num) hL) hb
  have hm : 0 < m := lt_min (by positivity) hd
  refine ⟨m / 2, A + L * R, by positivity, add_pos hA (mul_pos hL hR), ?_⟩
  intro v x y hv
  have hlog : A * Real.log (2 + |x| / S) ≤ A + L * |x| := by
    calc
      _ ≤ A * ((2 + |x| / S) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hA.le
      _ = _ := by dsimp only [L]; ring
  have hlinear : L * |x| ≤ (b / 2) * x ^ 2 + L * R := by
    rcases le_or_gt |x| R with hx | hx
    · exact (mul_le_mul_of_nonneg_left hx hL.le).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _)))
    · have hcut : (b / 2) * R = L := by
        dsimp only [R]
        field_simp
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx.le (show 0 ≤ b / 2 by positivity)) (abs_nonneg x)
      rw [hcut, mul_assoc, ← pow_two, sq_abs] at h
      exact h.trans (le_add_of_nonneg_right (mul_nonneg hL.le hR.le))
  have hy : y ^ 2 ≤ 2 * (x ^ 2 + (x - y) ^ 2) := by
    nlinarith only [sq_nonneg (2 * x - y)]
  have hdecay : (m / 2) * y ^ 2 ≤ (b / 2) * x ^ 2 + d * (x - y) ^ 2 := by
    calc
      _ ≤ (m / 2) * (2 * (x ^ 2 + (x - y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = m * x ^ 2 + m * (x - y) ^ 2 := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hheight : A * v ≤ (A + L * R) * v :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hL.le hR.le)) hv
  rw [sq_abs]
  linarith only [hlog, hlinear, hdecay, hheight]

end FPPFluctuations.Landscape.Single

end
