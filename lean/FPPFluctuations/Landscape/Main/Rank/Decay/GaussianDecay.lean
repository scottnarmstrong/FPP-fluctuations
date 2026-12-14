module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest

import FPPFluctuations.Landscape.Main.Rank.Decay.LiftBound
import FPPFluctuations.Landscape.Main.Rank.Ratio.SideOrder
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Gaussian decay of the finite-grid derivative ratio, ls:491–497, eq:decay. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem decay_left_floor {M c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ 0)
    {J : Finset ℝ} {g : J → ℝ} (hg : ∀ j : J, g j ≤ M - c * (j : ℝ) ^ 2)
    (s : ℝ) (hs : 0 < s) (j : J) (he : (j : ℝ) = contactPoint .left x s) :
    g j ≤ M - c * x ^ 2 := by
  change (j : ℝ) = x - s at he
  have hsq : x ^ 2 ≤ (j : ℝ) ^ 2 := by
    rw [he]
    nlinarith only [mul_nonneg hs.le (show 0 ≤ s - 2 * x by linarith only [hs, hx])]
  exact (hg j).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hsq hc) M)

private theorem decay_right_floor {M c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    {J : Finset ℝ} {g : J → ℝ} (hg : ∀ j : J, g j ≤ M - c * (j : ℝ) ^ 2)
    (s : ℝ) (hs : 0 < s) (j : J) (he : (j : ℝ) = contactPoint .right x s) :
    g j ≤ M - c * x ^ 2 := by
  change (j : ℝ) = x + s at he
  have hsq : x ^ 2 ≤ (j : ℝ) ^ 2 := by
    rw [he]
    nlinarith only [mul_nonneg hs.le (show 0 ≤ s + 2 * x by linarith only [hs, hx])]
  exact (hg j).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hsq hc) M)

theorem rank_gridDerivativeRatio_decay (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ (J : Finset ℝ) (g : J → ℝ) (x : J),
      (∀ j : J, g j ≤ M - c * (j : ℝ) ^ 2) →
      let q := Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2)) *
        (rankGridSide .left lam x J g (g x) / rankGridSide .left alpha x J g (g x)) *
        (rankGridSide .right nu x J g (g x) / rankGridSide .right alpha x J g (g x))
      0 ≤ q ∧ q ≤ C * Real.exp (C * |(x : ℝ)| - d * (x : ℝ) ^ 2) := by
  let a := lam.1 - alpha.1
  let b := nu.1 - alpha.1
  let d := min (c * a) (c * b)
  let A := lam.1 ^ 2 - nu.1 ^ 2
  let K := (1 - Real.exp (-(2 * alpha.1)))⁻¹
  let P := K ^ 2 * Real.exp ((a + b) * (M + 1))
  let C := max P |A|
  have hK : 0 < K := by
    apply inv_pos.mpr
    rw [sub_pos, Real.exp_lt_one_iff, neg_neg_iff_pos]
    exact mul_pos two_pos alpha.2
  have hP : 0 < P := mul_pos (pow_pos hK _) (Real.exp_pos _)
  have hd : 0 < d :=
    lt_min (mul_pos hc (sub_pos.mpr hal)) (mul_pos hc (sub_pos.mpr han))
  refine ⟨C, d, hP.trans_le (le_max_left _ _), hd, ?_⟩
  intro J g x hg
  let y : ℝ := x
  let L := rankGridSide .left lam y J g (g x) / rankGridSide .left alpha y J g (g x)
  let R := rankGridSide .right nu y J g (g x) / rankGridSide .right alpha y J g (g x)
  have hL : 0 ≤ L := (div_pos (rank_gridSide_pos .left lam y J g (g x))
    (rank_gridSide_pos .left alpha y J g (g x))).le
  have hR : 0 ≤ R := (div_pos (rank_gridSide_pos .right nu y J g (g x))
    (rank_gridSide_pos .right alpha y J g (g x))).le
  change 0 ≤ Real.exp (y * A) * L * R ∧
    Real.exp (y * A) * L * R ≤ C * Real.exp (C * |y| - d * y ^ 2)
  refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le hL) hR, ?_⟩
  let w := M - c * y ^ 2 + 1
  have hgM (j : J) : g j ≤ M :=
    (hg j).trans (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _)))
  have hzM : g x ≤ M + 1 := (hgM x).trans (le_add_of_nonneg_right zero_le_one)
  have hzw : g x ≤ w := (hg x).trans (le_add_of_nonneg_right zero_le_one)
  have hinner (side : ContactSide) (s : ℝ) (_hs : 0 < s) (j : J)
      (_he : (j : ℝ) = contactPoint side y s) : g j ≤ M + 1 - 1 := by
    rw [add_sub_cancel_right]
    exact hgM j
  have hlifts : ∃ wL wR : ℝ, L ≤ K * Real.exp (a * wL) ∧ R ≤ K * Real.exp (b * wR) ∧
      a * wL + b * wR ≤ (a + b) * (M + 1) - d * y ^ 2 := by
    rcases le_or_gt 0 y with hy | hy
    · have hfloor (s : ℝ) (hs : 0 < s) (j : J) (he : (j : ℝ) = contactPoint .right y s) :
          g j ≤ w - 1 := by
        simpa only [w, add_sub_cancel_right] using decay_right_floor hc.le hy hg s hs j he
      refine ⟨M + 1, w, rank_decay_gridSide_ratio_le .left alpha lam hal y J g hzM (hinner .left),
        rank_decay_gridSide_ratio_le .right alpha nu han y J g hzw hfloor, ?_⟩
      calc
        a * (M + 1) + b * w = (a + b) * (M + 1) - (c * b) * y ^ 2 := by dsimp [w]; ring
        _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) _
    · have hfloor (s : ℝ) (hs : 0 < s) (j : J) (he : (j : ℝ) = contactPoint .left y s) :
          g j ≤ w - 1 := by
        simpa only [w, add_sub_cancel_right] using decay_left_floor hc.le hy.le hg s hs j he
      refine ⟨w, M + 1, rank_decay_gridSide_ratio_le .left alpha lam hal y J g hzw hfloor,
        rank_decay_gridSide_ratio_le .right alpha nu han y J g hzM (hinner .right), ?_⟩
      calc
        a * w + b * (M + 1) = (a + b) * (M + 1) - (c * a) * y ^ 2 := by dsimp [w]; ring
        _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) _
  obtain ⟨wL, wR, hLL, hRR, hw⟩ := hlifts
  have hyA : y * A ≤ C * |y| := by
    calc
      y * A ≤ |y * A| := le_abs_self _
      _ = |A| * |y| := by rw [abs_mul, mul_comm]
      _ ≤ C * |y| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  calc
    Real.exp (y * A) * L * R ≤
        Real.exp (y * A) * (K * Real.exp (a * wL)) * (K * Real.exp (b * wR)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hLL (Real.exp_pos _).le) hRR hR (by positivity)
    _ = K ^ 2 * Real.exp (y * A + (a * wL + b * wR)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ K ^ 2 * Real.exp (((a + b) * (M + 1)) + (C * |y| - d * y ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.exp_monotone (by linarith only [hw, hyA])
    _ = P * Real.exp (C * |y| - d * y ^ 2) := by
      rw [Real.exp_add, ← mul_assoc]
    _ ≤ C * Real.exp (C * |y| - d * y ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end FPPFluctuations.Landscape.Rank
