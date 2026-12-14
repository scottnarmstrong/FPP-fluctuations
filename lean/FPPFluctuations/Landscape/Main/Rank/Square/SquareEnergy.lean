module

public import FPPFluctuations.Landscape.Main.Rank.Square.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

/-! A uniform square-energy estimate for deterministic monotone grids, as used at ls:616. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

private theorem rank_square_telescope {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (a i.succ - a i.castSucc)) = a (Fin.last n) - a 0 := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ a
  have h₂ := Fin.sum_univ_castSucc a
  linarith only [h₁, h₂]

theorem rank_square_energy_memLp {n : ℕ} {u : Fin (n + 1) → ℝ≥0}
    (hv : ∀ i, MemLp (X (u i)) 4 P) :
    MemLp (fun w => ∑ i : Fin n, (X (u i.succ) w - X (u i.castSucc) w) ^ 2) 2 P := by
  apply memLp_finsetSum
  intro i _
  simpa only [pow_two, Pi.sub_apply] using rank_square_memLp_mul ((hv _).sub (hv _)) ((hv _).sub (hv _))

theorem rank_square_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Integrable (fun w => f w ^ 2) P := by
  simpa only [pow_two] using rank_square_integrable_mul hf hf

theorem rank_square_integral_fourth {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun w => f w ^ 4) P := by
  have h : (fun w => f w ^ 4) = (fun w => (f w * f w) ^ 2) := by
    funext w
    ring
  rw [h]
  exact rank_square_integral_sq (rank_square_memLp_mul hf hf)

theorem rank_square_norm_two {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ w, f w ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), Real.sqrt_eq_rpow]
  norm_num [Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

/-- The expected square of the square energy is at most 68 times the fourth maximum moment. -/
theorem rank_square_energy_integral [IsProbabilityMeasure P]
    (hX : Martingale X ℱ P) (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u) (hub : ∀ i, u i ≤ T) :
    (∫ w, (∑ i : Fin n, (X (u i.succ) w - X (u i.castSucc) w) ^ 2) ^ 2 ∂P)
      ≤ 68 * ∫ w, (⨆ t : Icc (0 : ℝ≥0) T, |X t w|) ^ 4 ∂P := by
  let M (w : Ω) : ℝ := ⨆ t : Icc (0 : ℝ≥0) T, |X t w|
  let d (i : Fin n) (w : Ω) := X (u i.succ) w - X (u i.castSucc) w
  let q (w : Ω) := ∑ i, d i w ^ 2
  let a (i : Fin n) (w : Ω) := X (u i.castSucc) w * d i w
  let S (w : Ω) := ∑ i, a i w
  change (∫ w, q w ^ 2 ∂P) ≤ 68 * ∫ w, M w ^ 4 ∂P
  have hv (i : Fin (n + 1)) := rank_square_memLp_eval hX hcont hmax (hub i)
  have hq : MemLp q 2 P := rank_square_energy_memLp hv
  have ha (i : Fin n) : MemLp (a i) 2 P :=
    rank_square_memLp_mul (hv _) ((hv _).sub (hv _))
  have hS : MemLp S 2 P := memLp_finsetSum _ (fun i _ => ha i)
  have hM : Integrable (fun w => M w ^ 4) P := rank_square_integral_fourth hmax
  have hMq : Integrable (fun w => M w ^ 2 * q w) P := by
    simpa only [pow_two] using rank_square_integrable_mul (rank_square_memLp_mul hmax hmax) hq
  have hval (w : Ω) (hw : Continuous (fun t => X t w)) (i : Fin (n + 1)) :
      X (u i) w ^ 2 ≤ M w ^ 2 := by
    rw [← sq_abs (X (u i) w)]
    exact pow_le_pow_left₀ (abs_nonneg _) (rank_square_abs_le_max w hw (hub i)) 2
  have hdiag : (∫ w, S w ^ 2 ∂P) ≤ ∫ w, M w ^ 2 * q w ∂P := by
    have heq : (∫ w, S w ^ 2 ∂P) = ∫ w, ∑ i, a i w ^ 2 ∂P := by
      exact (rank_square_transform_integral hX hu hv).trans
        (integral_finsetSum _ (fun i _ => rank_square_integral_sq (ha i))).symm
    rw [heq]
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => rank_square_integral_sq (ha i))) hMq
    filter_upwards [hcont] with w hw
    change (∑ i, a i w ^ 2) ≤ M w ^ 2 * ∑ i, d i w ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show a i w ^ 2 = X (u i.castSucc) w ^ 2 * d i w ^ 2 by simp only [a, mul_pow]]
    exact mul_le_mul_of_nonneg_right (hval w hw _) (sq_nonneg _)
  have htel (w : Ω) : q w = X (u (Fin.last n)) w ^ 2 - X (u 0) w ^ 2 - 2 * S w := by
    have hi (i : Fin n) : d i w ^ 2 =
        (X (u i.succ) w ^ 2 - X (u i.castSucc) w ^ 2) - 2 * a i w := by
      dsimp [d, a]
      ring
    change (∑ i, d i w ^ 2) = _
    simp_rw [hi]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact congrArg (fun z => z - 2 * S w) (rank_square_telescope (fun i => X (u i) w ^ 2))
  have hfirst : (∫ w, q w ^ 2 ∂P) ≤ 2 * (∫ w, M w ^ 4 ∂P) + 8 * (∫ w, S w ^ 2 ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hM.const_mul _) ((rank_square_integral_sq hS).const_mul _)]
    apply integral_mono_ae (rank_square_integral_sq hq)
      ((hM.const_mul _).add ((rank_square_integral_sq hS).const_mul _))
    filter_upwards [hcont] with w hw
    let e := X (u (Fin.last n)) w ^ 2 - X (u 0) w ^ 2
    have he : |e| ≤ M w ^ 2 := abs_le.mpr
      ⟨by linarith only [hval w hw 0, sq_nonneg (X (u (Fin.last n)) w)],
       by linarith only [hval w hw (Fin.last n), sq_nonneg (X (u 0) w)]⟩
    have he2 : e ^ 2 ≤ M w ^ 4 := calc
      e ^ 2 = |e| ^ 2 := (sq_abs e).symm
      _ ≤ (M w ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he 2
      _ = M w ^ 4 := by ring
    change q w ^ 2 ≤ 2 * M w ^ 4 + 8 * S w ^ 2
    rw [htel]
    change (e - 2 * S w) ^ 2 ≤ 2 * M w ^ 4 + 8 * S w ^ 2
    nlinarith only [he2, sq_nonneg (e + 2 * S w)]
  have hsecond : 8 * (∫ w, M w ^ 2 * q w ∂P) ≤
      (1 / 2 : ℝ) * (∫ w, q w ^ 2 ∂P) + 32 * (∫ w, M w ^ 4 ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((rank_square_integral_sq hq).const_mul _) (hM.const_mul _)]
    apply integral_mono_ae (hMq.const_mul _)
      (((rank_square_integral_sq hq).const_mul _).add (hM.const_mul _))
    exact ae_of_all _ fun w => by
      change 8 * (M w ^ 2 * q w) ≤ (1 / 2 : ℝ) * q w ^ 2 + 32 * M w ^ 4
      nlinarith only [sq_nonneg (q w - 8 * M w ^ 2)]
  linarith only [hfirst, hdiag, hsecond]

end FPPFluctuations.Landscape.Rank
