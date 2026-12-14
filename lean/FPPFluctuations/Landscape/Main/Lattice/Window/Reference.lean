module

public import FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import FPPFluctuations.Curvature.Profile.Defs.Basic
public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
import Mathlib.Analysis.Calculus.Taylor

/-! The reference coordinates, Taylor bound and error rescaling for the cost window. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open Set CurvatureVariance FPPLattice FPPCurvature

theorem km4_window_lineOffset_eq (t h : ℝ) (x : Vertex 1) :
    lineOffset t h x = transverseOffset t x - h := by
  unfold lineOffset transverseOffset
  ring

theorem km4_window_tangentLine_eq (g : SmoothSlopeCost) (θ : Slope) (x : Vertex 1) :
    tangentLine g.1 θ (deriv (slopeCost g.1) θ) x = tangentCost g θ x :=
  rfl

private theorem km4_window_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {t d : ℝ} (hd : d ≠ 0) :
    ∃ x ∈ uIcc t (t + d), f (t + d) - f t - deriv f t * d =
      iteratedDeriv 2 f x * d ^ 2 / 2 := by
  have ht : t ≠ t + d := by
    intro heq
    apply hd
    linarith only [heq]
  obtain ⟨x, hx, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ht hf.contDiffOn
  have hdiff : derivWithin f (uIcc t (t + d)) t = deriv f t :=
    (hf.differentiable (by norm_num) t).derivWithin
      (uniqueDiffOn_uIcc ht t left_mem_uIcc)
  have heval : taylorWithinEval f 1 (uIcc t (t + d)) t (t + d) =
      f t + deriv f t * d := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one, hdiff, smul_eq_mul, mul_comm]
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  rw [heval] at hrem
  norm_num [Nat.factorial] at hrem
  linarith only [hrem]

/-- On the enlarged chart the one-sided shape remainder is bounded by the quadratic Taylor term. -/
theorem km4_window_profileK_le (g : SmoothSlopeCost) {B t s l y : ℝ}
    (hB : 0 ≤ B)
    (hcurv : ∀ x : ℝ, |x| ≤ 2 → iteratedDeriv 2 (slopeCost g.1) x ≤ B)
    (ht : |t| ≤ 1) (hs : 0 < s) (hsl : s ≤ l) (hy : |y| ≤ l) :
    profileK g.1 t l y ≤ B / 2 * y ^ 2 / s := by
  have hl := hs.trans_le hsl
  let d := y / l
  have hd : |d| ≤ 1 := by
    dsimp [d]
    rw [abs_div, abs_of_pos hl, div_le_one hl]
    exact hy
  have hrem : slopeCost g.1 (t + d) - slopeCost g.1 t - deriv (slopeCost g.1) t * d ≤
      B / 2 * d ^ 2 := by
    by_cases hd₀ : d = 0
    · simp [hd₀]
    obtain ⟨x, hx, heq⟩ := km4_window_taylor g.2 hd₀
    have hxt := abs_sub_left_of_mem_uIcc hx
    rw [add_sub_cancel_left] at hxt
    have hx₂ : |x| ≤ 2 := calc
      |x| = |(x - t) + t| := by rw [sub_add_cancel]
      _ ≤ |x - t| + |t| := abs_add_le _ _
      _ ≤ 2 := by linarith only [hxt, hd, ht]
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right (hcurv x hx₂) (sq_nonneg d)]
  calc
    profileK g.1 t l y ≤ l * (B / 2 * d ^ 2) := mul_le_mul_of_nonneg_left hrem hl.le
    _ = B / 2 * y ^ 2 / l := by dsimp [d]; field_simp
    _ ≤ B / 2 * y ^ 2 / s := div_le_div_of_nonneg_left (by positivity) hs hsl

/-- Absorb a fixed dilation of the reference height into a logarithmic error coefficient. -/
theorem km4_window_error_le
    {k B m q W R Z : ℝ} (hk : 0 < k) (hm : 1 ≤ m)
    (hq : 0 ≤ q) (hW : 0 < W) (hR : 0 ≤ R) (hZ : 1 ≤ Z)
    {d S : ℝ} (hd : 0 < d) (hwidth : d ≤ m * W) (hscale : R ≤ B * S) :
    k * (Z + Real.log (2 + q / W)) ^ k * R ≤
      (k * (1 + Real.log m) ^ k * B) * S * (Z + Real.log (2 + q / d)) ^ k := by
  let H := 2 + q / d
  let H' := 2 + q / W
  have hH : 2 ≤ H := le_add_of_nonneg_right (div_nonneg hq hd.le)
  have hH' : 2 ≤ H' := le_add_of_nonneg_right (div_nonneg hq hW.le)
  have hm₀ : 0 < m := by linarith only [hm]
  have hrat : q / W ≤ m * (q / d) := by
    apply (div_le_iff₀ hW).2
    calc
      q = (q / d) * d := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ (q / d) * (m * W) := mul_le_mul_of_nonneg_left hwidth (div_nonneg hq hd.le)
      _ = m * (q / d) * W := by ring
  have hHle : H' ≤ m * H := by
    dsimp [H, H']
    linarith only [hrat, hm]
  have hlog := Real.log_le_log (by linarith only [hH'] : 0 < H') hHle
  rw [Real.log_mul hm₀.ne' (by linarith only [hH] : H ≠ 0)] at hlog
  have hbase : 1 ≤ Z + Real.log H :=
    le_add_of_le_of_nonneg hZ (Real.log_nonneg (by linarith only [hH]))
  have hbase' : 0 ≤ Z + Real.log H' := by
    have hh := Real.log_nonneg (show 1 ≤ H' by linarith only [hH'])
    linarith only [hZ, hh]
  have hmLog : 0 ≤ Real.log m := Real.log_nonneg hm
  have hscaled : Z + Real.log H' ≤ (1 + Real.log m) * (Z + Real.log H) := by
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hbase hmLog]
  have hpow := Real.rpow_le_rpow hbase' hscaled hk.le
  rw [Real.mul_rpow (by positivity : 0 ≤ 1 + Real.log m)
    (by linarith only [hbase] : 0 ≤ Z + Real.log H)] at hpow
  change k * (Z + Real.log H') ^ k * R ≤
    (k * (1 + Real.log m) ^ k * B) * S * (Z + Real.log H) ^ k
  calc
    _ ≤ k * ((1 + Real.log m) ^ k * (Z + Real.log H) ^ k) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hk.le) hR
    _ ≤ k * ((1 + Real.log m) ^ k * (Z + Real.log H) ^ k) * (B * S) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

/-- Ordered costs between a common lower and upper bound have the same absolute-error budget. -/
theorem km4_window_abs_add_le {T D E K A : ℝ} (hTD : T ≤ D) (hK : 0 ≤ K)
    (hT : (1 - 1 / 2) * K - A ≤ T - E)
    (hD : D - E ≤ (1 + 1 / 2) * K + A) :
    |T - E| + |D - E| ≤ 3 * K + 2 * A := by
  have hT' : |T - E| ≤ 3 / 2 * K + A := by
    apply abs_le.mpr
    constructor <;> linarith only [hTD, hK, hT, hD]
  have hD' : |D - E| ≤ 3 / 2 * K + A := by
    apply abs_le.mpr
    constructor <;> linarith only [hTD, hK, hT, hD]
  linarith only [hT', hD']

end FPPFluctuations.Landscape.Lattice
