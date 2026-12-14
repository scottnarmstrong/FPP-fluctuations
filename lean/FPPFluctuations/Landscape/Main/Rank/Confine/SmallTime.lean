module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRightNhds

/-! Power comparisons for the confinement scales in ls:548–553. -/

public section

open Asymptotics Filter Set
open scoped Topology

namespace FPPFluctuations.Landscape.Rank

private theorem confine_eventually_log_ge (a : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a ≤ Real.log (1 / t) := by
  simpa only [one_div, Function.comp_apply] using
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop a

private theorem confine_eventually_pos :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
  self_mem_nhdsWithin

/-- A fixed power of the logarithmic window costs arbitrarily little of a positive time power. -/
theorem rank_confine_log_growth (D a b e ε : ℝ)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hbe : e < b) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      D * (5 + Real.log (1 / t) ^ 2) ^ a * t ^ b ≤ ε * t ^ e := by
  have H := (isLittleO_log_rpow_rpow_atTop (2 * a) (sub_pos.mpr hbe)).bound
    (show 0 < ε / (D * 6 ^ a + 1) from div_pos hε (by positivity))
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually H,
    confine_eventually_log_ge 1, confine_eventually_pos] with t hsmall hlog ht
  let l := Real.log (1 / t)
  have hl : 0 ≤ l := zero_le_one.trans hlog
  have hl2 : 1 ≤ l ^ 2 := by nlinarith only [hlog, sq_nonneg (l - 1)]
  have hw : (5 + l ^ 2) ^ a ≤ 6 ^ a * l ^ (2 * a) := by
    calc
      _ ≤ (6 * l ^ 2) ^ a := Real.rpow_le_rpow (by positivity) (by linarith only [hl2]) ha
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg l),
        ← Real.rpow_natCast_mul hl]; norm_num
  have hs : l ^ (2 * a) ≤ ε / (D * 6 ^ a + 1) * (t⁻¹) ^ (b - e) := by
    have hl' : 0 ≤ Real.log t⁻¹ := by simpa only [l, one_div] using hl
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg hl' _),
      Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _)] at hsmall
    simpa only [l, one_div] using hsmall
  calc
    _ ≤ D * (6 ^ a * l ^ (2 * a)) * t ^ b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hD) (by positivity)
    _ = (D * 6 ^ a) * (l ^ (2 * a) * t ^ b) := by ring
    _ ≤ (D * 6 ^ a + 1) * (l ^ (2 * a) * t ^ b) := by gcongr; linarith
    _ ≤ (D * 6 ^ a + 1) * (ε / (D * 6 ^ a + 1) * (t⁻¹) ^ (b - e) * t ^ b) := by
      gcongr
    _ = _ := by
      rw [Real.inv_rpow ht.le]
      have hpow : (t ^ (b - e))⁻¹ * t ^ b = t ^ e := by
        rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]
        congr 1
        ring
      rw [mul_assoc (ε / _) _ (t ^ b), hpow]
      have hcoef : D * 6 ^ a + 1 ≠ 0 := by positivity
      field_simp [hcoef]

/-- At small positive times the logarithmic-envelope failure is at most any prescribed power. -/
theorem rank_confine_envelope_tail (c κ p : ℝ) (hc : 0 < c) (hκ : 1 < κ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      1 ≤ Real.log (1 / t) ^ 2 ∧
        Real.exp (-c * (Real.log (1 / t) ^ 2) ^ κ) ≤ t ^ p := by
  filter_upwards [confine_eventually_log_ge (max 1 (p / c)), confine_eventually_pos]
    with t htlog ht
  let l := Real.log (1 / t)
  have hl : 1 ≤ l := (le_max_left _ _).trans htlog
  have hpl := (div_le_iff₀ hc).mp ((le_max_right _ _).trans htlog : p / c ≤ l)
  have hls : l ≤ l ^ 2 := by nlinarith only [hl, sq_nonneg (l - 1)]
  have hL : 1 ≤ l ^ 2 := hl.trans hls
  have hLκ : l ^ 2 ≤ (l ^ 2) ^ κ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hκ.le
  refine ⟨hL, ?_⟩
  rw [Real.rpow_def_of_pos ht, Real.exp_le_exp]
  have hlog : Real.log t = -l := by simp [l, one_div, Real.log_inv]
  rw [hlog]
  have hprod := mul_le_mul_of_nonneg_right hpl (zero_le_one.trans hl)
  have hp : p * l ≤ c * l ^ 2 := by nlinarith only [hprod]
  have hle := neg_le_neg (hp.trans (mul_le_mul_of_nonneg_left hLκ hc.le))
  simpa only [neg_mul, mul_neg, mul_comm l p] using hle

/-- The diagonal tail beats every positive or negative time power. -/
theorem rank_confine_diagonal_tail (c ω p : ℝ) (hc : 0 < c) (hω : 0 < ω) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Real.exp (-c * (t ^ (-(1 : ℝ) / 12)) ^ ω) ≤ t ^ p := by
  let a := ω / 12
  have ha : 0 < a := div_pos hω (by norm_num)
  have H := (isLittleO_exp_neg_mul_rpow_atTop hc (-p / a)).bound
    (show (0 : ℝ) < 1 from one_pos)
  filter_upwards [((tendsto_rpow_atTop ha).comp tendsto_inv_nhdsGT_zero).eventually H,
    confine_eventually_pos] with t hsmall ht
  have he : (-(1 : ℝ) / 12) * ω = -a := by dsimp [a]; ring
  have hp : a * (-p / a) = -p := by field_simp [ha.ne']
  have hv : (t ^ (-(1 : ℝ) / 12)) ^ ω = (t⁻¹) ^ a := by
    rw [← Real.rpow_mul ht.le, he, Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  rw [hv]
  simp only [Function.comp_apply] at hsmall
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _) _),
    ← Real.rpow_mul (inv_nonneg.mpr ht.le), hp, Real.rpow_neg (inv_nonneg.mpr ht.le)] at hsmall
  simpa only [Real.inv_rpow ht.le, inv_inv] using hsmall

end FPPFluctuations.Landscape.Rank
