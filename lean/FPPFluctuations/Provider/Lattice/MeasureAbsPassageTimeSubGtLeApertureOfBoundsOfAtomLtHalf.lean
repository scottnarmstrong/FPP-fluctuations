module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import Mathlib.Probability.Moments.Variance
import FPPFluctuations.Lattice.Tails.BlockFin
import FPPFluctuations.Lattice.PowFluc.Moments
import FPPFluctuations.Lattice.Classical.Passage
import FPPFluctuations.Lattice.Curv
import CurvatureVariance.Infra.FPP.MeanBasic
import CurvatureVariance.Infra.FPP.Model

/-! Provider for
`FPPLattice.measure_abs_passageTime_sub_gt_le_aperture_of_bounds_of_atom_lt_half`
(aperture.tex:83-95; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

/-- In the window `|y − n t₀| ≤ H n^{2/3}` the aperture threshold is at most
`(1 + H^{3/5}) n^{1/3} x²`. -/
private theorem aperture_window_threshold_le {n H t₀ x : ℝ} {y : ℝ} (hn : 1 ≤ n) (hH : 0 < H)
    (hx : 1 ≤ x) (hw : |y - n * t₀| ≤ H * n ^ ((2 : ℝ) / 3)) :
    n ^ ((1 : ℝ) / 3) * x + n ^ ((8 : ℝ) / 15) * |y / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)
      ≤ (1 + H ^ ((3 : ℝ) / 5)) * n ^ ((1 : ℝ) / 3) * x ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx7 : x ^ ((7 : ℝ) / 10) ≤ x ^ 2 := by
    calc x ^ ((7 : ℝ) / 10) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
      _ ≤ x ^ 2 := hx2
  have hdiv : |y / n - t₀| ≤ H * n ^ (-(1 : ℝ) / 3) := by
    have h1 : y / n - t₀ = (y - n * t₀) / n := by field_simp
    rw [h1, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    calc |y - n * t₀| ≤ H * n ^ ((2 : ℝ) / 3) := hw
      _ = H * n ^ (-(1 : ℝ) / 3) * n := by
        rw [mul_assoc, ← Real.rpow_add_one hn0.ne']; norm_num
  have hpow : n ^ ((8 : ℝ) / 15) * |y / n - t₀| ^ ((3 : ℝ) / 5) ≤
      H ^ ((3 : ℝ) / 5) * n ^ ((1 : ℝ) / 3) := by
    calc n ^ ((8 : ℝ) / 15) * |y / n - t₀| ^ ((3 : ℝ) / 5)
        ≤ n ^ ((8 : ℝ) / 15) * (H * n ^ (-(1 : ℝ) / 3)) ^ ((3 : ℝ) / 5) := by
          gcongr
      _ = H ^ ((3 : ℝ) / 5) * n ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow hH.le (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le,
          mul_left_comm, ← Real.rpow_add hn0]
        norm_num
  have hn3 : 0 ≤ n ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  have hx0 : 0 ≤ x ^ ((7 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
  calc n ^ ((1 : ℝ) / 3) * x +
        n ^ ((8 : ℝ) / 15) * |y / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)
      ≤ n ^ ((1 : ℝ) / 3) * x ^ 2 + H ^ ((3 : ℝ) / 5) * n ^ ((1 : ℝ) / 3) * x ^ 2 := by
        gcongr
    _ = _ := by ring

theorem measure_abs_passageTime_sub_gt_le_aperture_of_bounds_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
        P {ω | C * ((n : ℝ) ^ ((1 : ℝ) / 3) * x +
              (n : ℝ) ^ ((8 : ℝ) / 15) * |(y : ℝ) / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      ∀ H : ℝ, 0 < H → ∃ C_H : ℝ, 0 < C_H ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
        |(y : ℝ) - n * t₀| ≤ H * (n : ℝ) ^ ((2 : ℝ) / 3) →
        evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
            ENNReal.ofReal ((C_H * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ∧
          0 ≤ (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ∧
          (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ≤
            C_H * (n : ℝ) ^ ((1 : ℝ) / 3) :=
  by
    obtain ⟨C, hC, htail⟩ := exists_measure_abs_passageTime_sub_gt_le_of_bounds F hexp hatom P hP μ
      hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
    refine ⟨C, hC, htail, fun H hH => ?_⟩
    obtain ⟨K, hK, hmom⟩ := powFluc_moments_of_tail P
    have hA : 0 < 1 + H ^ ((3 : ℝ) / 5) := by positivity
    refine ⟨K * (C * (1 + H ^ ((3 : ℝ) / 5))), by positivity, fun n hn y hy hw => ?_⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb : 0 < C * (1 + H ^ ((3 : ℝ) / 5)) * (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    obtain ⟨hv, hm⟩ := hmom (Infra.FPP.measurable_passageTime_real 0 (vtx n y))
      (a := n * slopeCost μ ((y : ℝ) / n)) hb fun x hx => by
        refine (measure_mono fun ω hω => ?_).trans (htail n hn y hy x hx)
        simp only [mem_ofPred_eq] at hω ⊢
        refine lt_of_le_of_lt ?_ hω
        exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left
          (aperture_window_threshold_le hn' hH hx hw) hC.le).trans (le_of_eq (by ring)))
    have hlow : (n : ℝ) * slopeCost μ ((y : ℝ) / n) ≤ ∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P := by
      rw [← norm_point_vtx_eq_mul_slopeCost μ n hn y]
      exact Infra.FPP.le_meanTime (Infra.FPP.IsIIDWeights.measurePreserving_translate hP)
        (integrable_passageTime_of_exp F hexp P hP) hμ _
    refine ⟨hv.trans (ENNReal.ofReal_le_ofReal ?_), sub_nonneg.mpr hlow, hm.trans (le_of_eq ?_)⟩
    · exact le_of_eq (by ring)
    · ring

end FPPLattice.Provider

end
