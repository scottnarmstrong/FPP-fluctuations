module

public import FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Lattice.Convex.Basic
import FPPFluctuations.Lattice.IntPowerScale.Comparison
import FPPFluctuations.Lattice.RegInputs.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scale under a lower curvature bound only

A quadratic lower bound `d₀ v² ≤ g(t₀+v) − g(t₀) − b₀ v` of the tangent remainder bounds the
second difference below (`aperture.tex`, (G), lower half), hence `R(m,t₀) ≤ K m^{1/3}` by the
upper test of the scale equation (`intrinsic.tex`, lines 101–106). With the shift comparison of
`regularity.tex`, lines 159–161, this gives the envelope
`k R(n/k, t) ≤ K (k^{2/3} n^{1/3} + n (t − t₀)²)`, and its reciprocal-slope version.
-/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory CurvatureVariance
open scoped NNReal ENNReal

/-- The lower half of (G) bounds the symmetric second difference at `t₀` below. -/
theorem regLT_secondDiff_lower (μ : PtNorm 1) {t₀ d₀ b₀ r : ℝ}
    (hG : ∀ v : ℝ, |v| ≤ r → d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v) :
    ∀ u : ℝ, |u| ≤ r → d₀ * u ^ 2 ≤ secondDiff μ t₀ u := by
  intro u hu
  have hl := hG u hu
  have hl' := hG (-u) ((abs_neg u).trans_le hu)
  rw [← sub_eq_add_neg, neg_sq, mul_neg] at hl'
  unfold secondDiff
  linarith only [hl, hl']

/-- Beyond the curvature window the second difference still grows linearly. -/
theorem regLT_secondDiff_lower_linear (μ : PtNorm 1) {t₀ d₀ b₀ r : ℝ} (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r → d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v) :
    ∀ u : ℝ, r ≤ u → d₀ * r * u ≤ secondDiff μ t₀ u := by
  intro u hu
  have hu₀ : 0 < u := hr.trans_le hu
  have hdr := regLT_secondDiff_lower μ hG r (abs_of_pos hr).le
  have hdiv := secondDiff_div_le μ t₀ hu₀.le ((one_le_div hr).2 hu)
  rw [div_div_cancel₀ hu₀.ne', div_div_eq_mul_div, le_div_iff₀ hu₀] at hdiv
  have h := (mul_le_mul_of_nonneg_right hdr hu₀.le).trans hdiv
  have hr' : d₀ * r * u * r = d₀ * r ^ 2 * u := by ring
  nlinarith only [h, hr, hr']

/-- `R(m,t₀) ≤ K m^{1/3}` for all `m ≥ 1` under the lower half of (G). -/
theorem regLT_scaleR_le_rpow (μ : PtNorm 1) {t₀ d₀ b₀ r : ℝ} (hd₀ : 0 < d₀) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r → d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℝ, 1 ≤ m → scaleR μ m t₀ ≤ K * m ^ ((1 : ℝ) / 3) := by
  let K := 1 + 1 / d₀ + 1 / (d₀ * r)
  have hK1 : 1 ≤ K := by dsimp [K]; have := div_pos one_pos hd₀; have := div_pos one_pos (mul_pos hd₀ hr); linarith
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hdK : 1 ≤ d₀ * K := by
    have h : d₀ * (1 / d₀) = 1 := by field_simp
    have : 1 / d₀ ≤ K := by dsimp [K]; have := div_pos one_pos (mul_pos hd₀ hr); linarith
    nlinarith only [h, this, hd₀]
  have hdrK : 1 ≤ d₀ * r * K := by
    have h : d₀ * r * (1 / (d₀ * r)) = 1 := by field_simp
    have : 1 / (d₀ * r) ≤ K := by dsimp [K]; have := div_pos one_pos hd₀; linarith
    nlinarith only [h, this, mul_pos hd₀ hr]
  refine ⟨K, hK0, fun m hm => ?_⟩
  have hm₀ : 0 < m := one_pos.trans_le hm
  set q := m ^ ((1 : ℝ) / 3) with hq_def
  have hq : 0 < q := Real.rpow_pos_of_pos hm₀ _
  have hq1 : 1 ≤ q := Real.one_le_rpow hm (by norm_num)
  have hq3 : q ^ 3 = m := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hm₀.le]; norm_num
  apply int_scaleR_le_of_le_mul_secondDiff μ hm₀ t₀ (mul_pos hK0 hq)
  have hu : (K * q) ^ 2 / m = K ^ 2 / q := by
    rw [← hq3]; field_simp
  rw [hu]
  set u := K ^ 2 / q
  have hu₀ : 0 < u := div_pos (pow_pos hK0 2) hq
  have hmu : m * u = K ^ 2 * q ^ 2 := by rw [← hq3]; dsimp [u]; field_simp
  rcases le_or_gt u r with hur | hur
  · have hd := regLT_secondDiff_lower μ hG u ((abs_of_pos hu₀).trans_le hur)
    have hmu2 : m * (d₀ * u ^ 2) = d₀ * K ^ 4 * q := by
      have : m * u ^ 2 = (m * u) * u := by ring
      rw [mul_left_comm, this, hmu]; dsimp [u]; field_simp
    calc K * q ≤ (d₀ * K) * K ^ 2 * K * q := by
          have h1 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
          have : 1 ≤ (d₀ * K) * K ^ 2 := one_le_mul_of_one_le_of_one_le hdK h1
          rw [show d₀ * K * K ^ 2 * K * q = (d₀ * K * K ^ 2) * (K * q) by ring]
          exact le_mul_of_one_le_left (mul_pos hK0 hq).le this
      _ = m * (d₀ * u ^ 2) := by rw [hmu2]; ring
      _ ≤ m * secondDiff μ t₀ u := mul_le_mul_of_nonneg_left hd hm₀.le
  · have hd := regLT_secondDiff_lower_linear μ hr hG u hur.le
    calc K * q ≤ (d₀ * r * K) * q * K * q := by
          have : 1 ≤ (d₀ * r * K) * q := one_le_mul_of_one_le_of_one_le hdrK hq1
          rw [show d₀ * r * K * q * K * q = (d₀ * r * K * q) * (K * q) by ring]
          exact le_mul_of_one_le_left (mul_pos hK0 hq).le this
      _ = m * (d₀ * r * u) := by
          rw [show m * (d₀ * r * u) = d₀ * r * (m * u) by ring, hmu]; ring
      _ ≤ m * secondDiff μ t₀ u := mul_le_mul_of_nonneg_left hd hm₀.le

private theorem regLT_amgm {p w : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) :
    p ^ 3 * w ≤ (p ^ 2 + w ^ 2) ^ 2 := by
  rcases le_total w p with h | h
  · have : p ^ 3 * w ≤ p ^ 3 * p := mul_le_mul_of_nonneg_left h (pow_nonneg hp 3)
    nlinarith only [this, sq_nonneg w, sq_nonneg p, mul_nonneg (sq_nonneg p) (sq_nonneg w)]
  · have h3 : p ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ hp h 3
    have : p ^ 3 * w ≤ w ^ 3 * w := mul_le_mul_of_nonneg_right h3 hw
    nlinarith only [this, sq_nonneg w, sq_nonneg p, mul_nonneg (sq_nonneg p) (sq_nonneg w)]

/-- `√(k n D) ≤ k^{2/3} n^{1/3} + n D²`, in the variables `p = k^{1/3}`, `q = n^{1/3}`. -/
private theorem regLT_sqrt_le {p q D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) :
    Real.sqrt (p ^ 3 * q ^ 3 * D) ≤ p ^ 2 * q + q ^ 3 * D ^ 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h := regLT_amgm hp (mul_nonneg hq hD)
  have e1 : p ^ 3 * q ^ 3 * D = q ^ 2 * (p ^ 3 * (q * D)) := by ring
  have e2 : (p ^ 2 * q + q ^ 3 * D ^ 2) ^ 2 = q ^ 2 * (p ^ 2 + (q * D) ^ 2) ^ 2 := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg q)

/-- The envelope `k R(n/k, t) ≤ K (k^{2/3} n^{1/3} + n (t − t₀)²)` for `1 ≤ k ≤ n`, `|t| ≤ 2`. -/
theorem regLT_mul_scaleR_le (μ : PtNorm 1) {t₀ d₀ b₀ r : ℝ} (ht₀ : |t₀| ≤ 2) (hd₀ : 0 < d₀)
    (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r → d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v) :
    ∃ K : ℝ, 0 < K ∧ ∀ n k : ℝ, 1 ≤ k → k ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      k * scaleR μ (n / k) t ≤
        K * (k ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) + n * (t - t₀) ^ 2) := by
  obtain ⟨K₁, hK₁, hscale⟩ := regLT_scaleR_le_rpow μ hd₀ hr hG
  obtain ⟨C, hC, hshift⟩ := reg_scaleR_shift μ
  refine ⟨C * (K₁ + 1), by positivity, fun n k hk hkn t ht => ?_⟩
  have hk₀ : 0 < k := one_pos.trans_le hk
  have hn₀ : 0 < n := hk₀.trans_le hkn
  have hs : 1 ≤ n / k := (one_le_div hk₀).2 hkn
  have hsh := hshift t₀ t ht₀ ht (n / k) hs
  have hb := hscale (n / k) hs
  set p := k ^ ((1 : ℝ) / 3) with hp_def
  set q := n ^ ((1 : ℝ) / 3) with hq_def
  have hp : 0 < p := Real.rpow_pos_of_pos hk₀ _
  have hq : 0 < q := Real.rpow_pos_of_pos hn₀ _
  have hp3 : p ^ 3 = k := by
    rw [hp_def, ← Real.rpow_natCast, ← Real.rpow_mul hk₀.le]; norm_num
  have hq3 : q ^ 3 = n := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]; norm_num
  have hp2 : k ^ ((2 : ℝ) / 3) = p ^ 2 := by
    rw [hp_def, ← Real.rpow_natCast, ← Real.rpow_mul hk₀.le]; norm_num
  have hsq : (n / k) ^ ((1 : ℝ) / 3) = q / p := Real.div_rpow hn₀.le hk₀.le _
  rw [hsq] at hb
  set D := |t - t₀|
  have hD : 0 ≤ D := abs_nonneg _
  have hD2 : (t - t₀) ^ 2 = D ^ 2 := (sq_abs _).symm
  have hroot : k * Real.sqrt (n / k * D) ≤ p ^ 2 * q + q ^ 3 * D ^ 2 := by
    have e : k * Real.sqrt (n / k * D) = Real.sqrt (p ^ 3 * q ^ 3 * D) := by
      have h : p ^ 3 * q ^ 3 * D = k ^ 2 * (n / k * D) := by
        rw [hp3, hq3]; field_simp
      rw [h, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk₀.le]
    rw [e]; exact regLT_sqrt_le hp.le hq.le hD
  have hkb : k * (K₁ * (q / p)) = K₁ * (p ^ 2 * q) := by
    rw [← hp3]; field_simp
  have hR0 : 0 ≤ p ^ 2 * q := by positivity
  have hS0 : 0 ≤ q ^ 3 * D ^ 2 := by positivity
  calc k * scaleR μ (n / k) t
      ≤ k * (C * (scaleR μ (n / k) t₀ + Real.sqrt (n / k * D))) :=
        mul_le_mul_of_nonneg_left hsh hk₀.le
    _ = C * (k * scaleR μ (n / k) t₀ + k * Real.sqrt (n / k * D)) := by ring
    _ ≤ C * (K₁ * (p ^ 2 * q) + (p ^ 2 * q + q ^ 3 * D ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hroot) hC.le
        rw [← hkb]; exact mul_le_mul_of_nonneg_left hb hk₀.le
    _ ≤ C * (K₁ + 1) * (p ^ 2 * q + q ^ 3 * D ^ 2) := by
        rw [mul_assoc]; gcongr; nlinarith only [hR0, hS0, hK₁]
    _ = C * (K₁ + 1) * (k ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) + n * (t - t₀) ^ 2) := by
        rw [hp2, hD2, hq3]

/-- The reciprocal-slope envelope: for `n < |y| ≤ 2n` and `1 ≤ k ≤ |y|`,
`k R(|y|/k, n/|y|) ≤ K (k^{2/3} n^{1/3} + n (y/n − t₀)²)`. -/
theorem regLT_mul_scaleR_reciprocal_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {t₀ d₀ b₀ r : ℝ} (ht₀ : |t₀| ≤ 2) (hd₀ : 0 < d₀)
    (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r → d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v) :
    ∃ K : ℝ, 0 < K ∧ ∀ n y k : ℝ, 1 ≤ k → k ≤ |y| → n < |y| → |y| ≤ 2 * n →
      k * scaleR μ (|y| / k) (n / |y|) ≤
        K * (k ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) + n * (y / n - t₀) ^ 2) := by
  obtain ⟨K, hK, henv⟩ := regLT_mul_scaleR_le μ ht₀ hd₀ hr hG
  obtain ⟨C, hC, hrec⟩ := reg_scaleR_reciprocal F hexp hatom P hP μ hμ
  refine ⟨C * K * 2, by positivity, fun n y k hk hky hny hyn => ?_⟩
  have hk₀ : 0 < k := one_pos.trans_le hk
  have hn₀ : 0 < n := by linarith
  have hy₀ : 0 < |y| := hk₀.trans_le hky
  have hs : 1 ≤ |y| / k := (one_le_div hk₀).2 hky
  have hta : |y / n| = |y| / n := by rw [abs_div, abs_of_pos hn₀]
  have ht1 : 1 ≤ |y / n| := by rw [hta]; exact (one_le_div hn₀).2 hny.le
  have ht2 : |y / n| ≤ 2 := by rw [hta]; exact (div_le_iff₀ hn₀).2 hyn
  have hinv : |y / n|⁻¹ = n / |y| := by rw [hta, inv_div]
  have h1 := (hrec (y / n) ht1 ht2 (|y| / k) hs).1
  rw [hinv] at h1
  have h2 := henv |y| k hk hky (y / n) ht2
  have hcube : |y| ^ ((1 : ℝ) / 3) ≤ 2 * n ^ ((1 : ℝ) / 3) := by
    calc |y| ^ ((1 : ℝ) / 3) ≤ (2 * n) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hy₀.le hyn (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hn₀.le
      _ ≤ 2 * n ^ ((1 : ℝ) / 3) := by
          gcongr
          calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hk23 : 0 ≤ k ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hk₀.le _
  have hsq : 0 ≤ (y / n - t₀) ^ 2 := sq_nonneg _
  have h3 : k ^ ((2 : ℝ) / 3) * |y| ^ ((1 : ℝ) / 3) + |y| * (y / n - t₀) ^ 2 ≤
      2 * (k ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) + n * (y / n - t₀) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hcube hk23
    have := mul_le_mul_of_nonneg_right hyn hsq
    nlinarith only [this, mul_le_mul_of_nonneg_left hcube hk23]
  calc k * scaleR μ (|y| / k) (n / |y|) ≤ k * (C * scaleR μ (|y| / k) (y / n)) :=
        mul_le_mul_of_nonneg_left h1 hk₀.le
    _ = C * (k * scaleR μ (|y| / k) (y / n)) := by ring
    _ ≤ C * (K * (k ^ ((2 : ℝ) / 3) * |y| ^ ((1 : ℝ) / 3) + |y| * (y / n - t₀) ^ 2)) := by
        gcongr
    _ ≤ C * (K * (2 * (k ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) + n * (y / n - t₀) ^ 2))) := by
        gcongr
    _ = C * K * 2 * (k ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) + n * (y / n - t₀) ^ 2) := by ring

/-- The envelope in the two argument forms of `regLT_measure_lower_tail_le`: with `t = y/n`, for
`|y| ≤ n` the scale `R(n/k, y/n)`, and for `n < |y| ≤ 2n` the swapped scale `R(|y|/k, n/|y|)`,
both times `k` are at most `K (k^{2/3} n^{1/3} + n (y/n − t₀)²)`. -/
theorem regLT_mul_scaleR_le_envelope (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {t₀ d₀ b₀ r : ℝ} (ht₀ : |t₀| ≤ 2) (hd₀ : 0 < d₀)
    (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r → d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ y : ℤ,
      (|y| ≤ n → (k : ℝ) * scaleR μ ((n : ℝ) / k) ((y : ℝ) / n) ≤
        K * ((k : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) + n * ((y : ℝ) / n - t₀) ^ 2)) ∧
      ((n : ℤ) < |y| → |y| ≤ 2 * (n : ℤ) →
        (k : ℝ) * scaleR μ (|(y : ℝ)| / k) ((n : ℝ) / |(y : ℝ)|) ≤
          K * ((k : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) +
            n * ((y : ℝ) / n - t₀) ^ 2)) := by
  obtain ⟨K₁, hK₁, henv⟩ := regLT_mul_scaleR_le μ ht₀ hd₀ hr hG
  obtain ⟨K₂, hK₂, hrec⟩ :=
    regLT_mul_scaleR_reciprocal_le F hexp hatom P hP μ hμ ht₀ hd₀ hr hG
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, fun n hn k hk hkn y => ⟨fun hy => ?_, fun hy hy2 => ?_⟩⟩
  · have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hyR : |(y : ℝ)| ≤ n := by rw [← Int.cast_abs]; exact_mod_cast hy
    have ht : |(y : ℝ) / n| ≤ 2 := by
      rw [abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀]; linarith
    refine (henv n k hk1 hkn' _ ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    positivity
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hyR : (n : ℝ) < |(y : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hy
    have hy2R : |(y : ℝ)| ≤ 2 * n := by rw [← Int.cast_abs]; exact_mod_cast hy2
    refine (hrec n y k hk1 (hkn'.trans hyR.le) hyR hy2R).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
    positivity

end FPPLattice

end
