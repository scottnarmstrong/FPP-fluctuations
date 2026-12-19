module

public import FPPFluctuations.Lattice.RegLT.Event
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FPPFluctuations.Lattice.Convex.Basic
import FPPFluctuations.Lattice.RegLT.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assembly of the lower tail at the scale `u n^{1/3}`

The lower tail `P(T(0,(n,y)) < n g(y/n) − C n (y/n − t₀)² − u n^{1/3}) ≤ C exp(−c u^{3/2})`
under the lower half of (G) at `t₀`. With `k = ⌊(u/K')^{3/2}⌋`, the envelope
`k R_k ≤ K (k^{2/3} n^{1/3} + n (y/n − t₀)²)` (`regLT_mul_scaleR_le_envelope`) puts the event
inside the event of `regLT_measure_lower_tail_le` at scale `k`, whose probability is at most
`C e^{−ck}`. The event is empty unless `u < G n^{2/3}` with `G` a bound for `g` on `[−2, 2]`,
which forces `k ≤ n`; for `k = 0` the bound is trivial.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

/-- `g = slopeCost μ` is bounded on `[−2, 2]` by an explicit positive constant. -/
private theorem regLT_slopeCost_le_bound (μ : PtNorm 1) {t : ℝ} (ht : |t| ≤ 2) :
    slopeCost μ t ≤ |slopeCost μ 0| + 2 * μ.1 (pt2 0 1) + 1 := by
  have hs := abs_slopeCost_sub_le μ t 0
  rw [sub_zero] at hs
  have h0 := apply_nonneg μ.1 (pt2 0 1)
  have ht' := mul_le_mul_of_nonneg_left ht h0
  have h1 := le_abs_self (slopeCost μ t - slopeCost μ 0)
  have h2 := le_abs_self (slopeCost μ 0)
  linarith only [hs, ht', h1, h2]

/-- For `k = ⌊s^{3/2}⌋₊` with `s ≥ 0`, `k^{2/3} ≤ s`. -/
private theorem regLT_floor_rpow_le {s : ℝ} (hs : 0 ≤ s) :
    ((⌊s ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ s := by
  have hk := Nat.floor_le (Real.rpow_nonneg hs ((3 : ℝ) / 2))
  calc ((⌊s ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
      ≤ (s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hk (by norm_num)
    _ = s := by rw [← Real.rpow_mul hs]; norm_num

/-- **Lower tail of `T(0,(n,y))` at the scale `u n^{1/3}`** (node L-REG-LT), assembled from
`regLT_measure_lower_tail_le` and `regLT_mul_scaleR_le_envelope`. -/
theorem regLT_lower_tail_assembly (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ b₀ r : ℝ) (hd₀ : 0 < d₀) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ u : ℝ, 1 ≤ u →
      P {ω | C * n * ((y : ℝ) / n - t₀) ^ 2 + u * (n : ℝ) ^ ((1 : ℝ) / 3) <
          n * slopeCost μ ((y : ℝ) / n) - (passageTime ω 0 (vtx n y) : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * u ^ ((3 : ℝ) / 2)))) := by
  obtain ⟨cE, CE, hcE, hCE, hev⟩ := regLT_measure_lower_tail_le F hexp hatom P hP μ hμ
  obtain ⟨K, hK, henv⟩ := regLT_mul_scaleR_le_envelope F hexp hatom P hP μ hμ
    (ht₀.trans (by norm_num)) hd₀ hr hG
  set G := |slopeCost μ 0| + 2 * μ.1 (pt2 0 1) + 1 with hG_def
  have hG0 : 0 < G := by
    have := apply_nonneg μ.1 (pt2 0 1); have := abs_nonneg (slopeCost μ 0); linarith
  set K' := max 1 (max G (CE * K)) with hK'_def
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hK'0 : 0 < K' := one_pos.trans_le hK'1
  have hK'G : G ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have hK'E : CE * K ≤ K' := (le_max_right _ _).trans (le_max_right _ _)
  have hKp : 0 < K' ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hK'0 _
  refine ⟨cE / K' ^ ((3 : ℝ) / 2), max (CE * K) ((CE + 1) * Real.exp cE), div_pos hcE hKp,
    lt_max_of_lt_left (mul_pos hCE hK), fun n hn y hy u hu => ?_⟩
  set C := max (CE * K) ((CE + 1) * Real.exp cE) with hC_def
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  set s := u / K' with hs_def
  have hs0 : 0 ≤ s := div_nonneg hu0 hK'0.le
  -- the exponent `c u^{3/2}` equals `cE s^{3/2}`
  have hexpo : cE / K' ^ ((3 : ℝ) / 2) * u ^ ((3 : ℝ) / 2) = cE * s ^ ((3 : ℝ) / 2) := by
    rw [hs_def, Real.div_rpow hu0 hK'0.le]; ring
  rw [hexpo]
  set k := ⌊s ^ ((3 : ℝ) / 2)⌋₊ with hk_def
  have hk23 : (k : ℝ) ^ ((2 : ℝ) / 3) ≤ s := regLT_floor_rpow_le hs0
  have hklt : s ^ ((3 : ℝ) / 2) < k + 1 := Nat.lt_floor_add_one _
  have hCexp : (CE + 1) * Real.exp cE ≤ C := le_max_right _ _
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · -- `k = 0`: the trivial bound
    refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [hk0, Nat.cast_zero, zero_add] at hklt
    have h1 : 1 ≤ Real.exp cE * Real.exp (-(cE * s ^ ((3 : ℝ) / 2))) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith only [hklt, hcE])
    have hpos := Real.exp_pos (-(cE * s ^ ((3 : ℝ) / 2)))
    nlinarith only [h1, hCexp, hpos, hCE, Real.exp_pos cE]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hnR _
  have hD : 0 ≤ (n : ℝ) * ((y : ℝ) / n - t₀) ^ 2 := by positivity
  have hCK : CE * K ≤ C := le_max_left _ _
  -- the key comparison `CE K (k^{2/3} n^{1/3} + n D²) ≤ C n D² + u n^{1/3}`
  have hcmp : CE * (K * ((k : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) +
      n * ((y : ℝ) / n - t₀) ^ 2)) ≤
      C * n * ((y : ℝ) / n - t₀) ^ 2 + u * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : CE * K * (k : ℝ) ^ ((2 : ℝ) / 3) ≤ u := by
      calc CE * K * (k : ℝ) ^ ((2 : ℝ) / 3) ≤ K' * s :=
            mul_le_mul hK'E hk23 (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK'0.le
        _ = u := by rw [hs_def]; field_simp
    have h2 := mul_le_mul_of_nonneg_right h1 hq.le
    have h3 := mul_le_mul_of_nonneg_right hCK hD
    nlinarith only [h2, h3]
  -- the target bound from the event bound at scale `k`
  have hfin : ENNReal.ofReal (CE * Real.exp (-(cE * k))) ≤
      ENNReal.ofReal (C * Real.exp (-(cE * s ^ ((3 : ℝ) / 2)))) := by
    apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (-(cE * k)) ≤ Real.exp cE * Real.exp (-(cE * s ^ ((3 : ℝ) / 2))) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith only [hklt, hcE]
    have hpos := Real.exp_pos (-(cE * s ^ ((3 : ℝ) / 2)))
    calc CE * Real.exp (-(cE * k)) ≤ CE * (Real.exp cE * Real.exp (-(cE * s ^ ((3 : ℝ) / 2)))) :=
          mul_le_mul_of_nonneg_left he hCE.le
      _ ≤ C * Real.exp (-(cE * s ^ ((3 : ℝ) / 2))) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hpos.le
          nlinarith only [hCexp, Real.exp_pos cE]
  by_cases hkn : k ≤ n
  · have hev' := hev n hn k hk1 hkn y
    have henv' := henv n hn k hk1 hkn y
    rcases le_or_gt |y| (n : ℤ) with hyn | hyn
    · refine (measure_mono fun ω hω => ?_).trans ((hev'.1 hyn).trans hfin)
      have hR := mul_le_mul_of_nonneg_left (henv'.1 hyn) hCE.le
      simp only [mem_ofPred_eq] at hω ⊢
      linarith only [hR, hcmp, hω]
    · have hy2 : |y| ≤ 2 * (n : ℤ) := by
        have : ((|y| : ℤ) : ℝ) ≤ ((2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; exact hy
        exact_mod_cast this
      refine (measure_mono fun ω hω => ?_).trans ((hev'.2 hyn).trans hfin)
      have hR := mul_le_mul_of_nonneg_left (henv'.2 hyn hy2) hCE.le
      simp only [mem_ofPred_eq] at hω ⊢
      linarith only [hR, hcmp, hω]
  · -- `k > n`: the event is empty
    refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by simp)
    exfalso
    simp only [mem_ofPred_eq] at hω
    have hT : (0 : ℝ) ≤ (passageTime ω 0 (vtx n y) : ℝ) := NNReal.coe_nonneg _
    have ht : |(y : ℝ) / n| ≤ 2 := by
      rw [abs_div, Nat.abs_cast, div_le_iff₀ hnR]; exact hy
    have hg := mul_le_mul_of_nonneg_left (regLT_slopeCost_le_bound μ ht) hnR.le
    have hCD : 0 ≤ C * n * ((y : ℝ) / n - t₀) ^ 2 := by
      rw [mul_assoc]; exact mul_nonneg (le_max_left _ _ |>.trans' (mul_pos hCE hK).le) hD
    -- `u n^{1/3} < G n`, so `k^{2/3} n^{1/3} < n = n^{2/3} n^{1/3}`
    have hun : u * (n : ℝ) ^ ((1 : ℝ) / 3) < G * n := by linarith only [hω, hT, hg, hCD]
    have hkG : G * (k : ℝ) ^ ((2 : ℝ) / 3) ≤ u := by
      calc G * (k : ℝ) ^ ((2 : ℝ) / 3) ≤ K' * s :=
            mul_le_mul hK'G hk23 (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK'0.le
        _ = u := by rw [hs_def]; field_simp
    have hsplit : (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hnR]; norm_num
    have hlt : (k : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h := mul_le_mul_of_nonneg_right hkG hq.le
      have hun' : u * (n : ℝ) ^ ((1 : ℝ) / 3) <
          G * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
        hun.trans_eq (by rw [← hsplit])
      have h' : G * ((k : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) <
          G * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
        linarith only [h, hun']
      exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left h' hG0.le) hq.le
    have hkn' : (k : ℝ) < n :=
      (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) hnR.le (by norm_num)).1 hlt
    exact hkn (by exact_mod_cast hkn'.le)

end FPPLattice

end
