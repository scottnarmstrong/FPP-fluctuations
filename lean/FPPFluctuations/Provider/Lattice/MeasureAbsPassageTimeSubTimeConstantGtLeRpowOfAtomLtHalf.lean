module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
import FPPFluctuations.Lattice.PowFluc.Chart
import FPPFluctuations.Lattice.PowFluc.Moments
import FPPFluctuations.Lattice.PowFluc.Scale
import FPPFluctuations.Lattice.PowShape.Finishing
import FPPFluctuations.Lattice.ScMain.Finishing
import FPPFluctuations.Lattice.Curv
import CurvatureVariance.Infra.FPP.Walks

/-! Provider for
`FPPLattice.measure_abs_passageTime_sub_timeConstant_gt_le_rpow_of_atom_lt_half`
(power.tex:91-105; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

theorem measure_abs_passageTime_sub_timeConstant_gt_le_rpow_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    (∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ∀ z : Vertex 1, z ≠ 0 →
      (∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 2 - ξ) <
            |(passageTime ω 0 z : ℝ) - μ.1 (point z)|} ≤ ENNReal.ofReal (Real.exp (-x))) ∧
      evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
        ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - ξ)) ^ 2) ∧
      (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.1 (point z) ≤
        C * ‖point z‖ ^ ((1 : ℝ) / 2 - ξ)) ∧
    ∀ p c : ℝ, 2 ≤ p → 0 < c →
      (∀ t : ℝ, |t| ≤ 1 → ∀ v : ℝ, |v| ≤ 1 →
        c * |v| ^ p ≤ slopeCost μ (t + v) - slopeCost μ t - deriv (slopeCost μ) t * v) →
      ∃ C : ℝ, 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
        (∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) <
              |(passageTime ω 0 z : ℝ) - μ.1 (point z)|} ≤ ENNReal.ofReal (Real.exp (-x))) ∧
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))) ^ 2) ∧
        (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.1 (point z) ≤
          C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) :=
  by
    obtain ⟨p₀, c₀, α, -, hp₀, hc₀, -, -, -, htan₀, hC1, -, -⟩ :=
      pow_shape_of_atom_lt_half F hexp hatom P hP μ hμ
    obtain ⟨B, hB, hscTail⟩ := measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half
      F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
    obtain ⟨K, hK, hmoments⟩ := powFluc_moments_of_tail P
    have h2 : ∀ p c : ℝ, 2 ≤ p → 0 < c →
        (∀ t : ℝ, |t| ≤ 1 → ∀ v : ℝ, |v| ≤ 1 →
          c * |v| ^ p ≤ slopeCost μ (t + v) - slopeCost μ t - deriv (slopeCost μ) t * v) →
        ∃ C : ℝ, 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) <
                |(passageTime ω 0 z : ℝ) - μ.1 (point z)|} ≤ ENNReal.ofReal (Real.exp (-x))) ∧
          evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
            ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))) ^ 2) ∧
          (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.1 (point z) ≤
            C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) := by
      intro p c hp hc htangent
      obtain ⟨A, hA, hscales⟩ := powFluc_scales_of_tangent μ p c α hp hc hC1 htangent
      let β := (1 : ℝ) / 2 - 1 / (4 * p - 2)
      have hβ : 0 ≤ β := by
        dsimp [β]
        have h := (powFluc_exponent p hp).2.1
        linarith only [h]
      refine ⟨K * (B * A), mul_pos (zero_lt_one.trans_le hK) (mul_pos hB hA), ?_⟩
      intro z hz
      obtain ⟨n, y, hn, hy, hnlen, htransport⟩ := powFluc_chart_tail hP hμ z hz
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn₀ := zero_lt_one.trans_le hn₁
      let t : ℝ := (y : ℝ) / n
      have ht : |t| ≤ 1 := by
        dsimp [t]
        rw [abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀, one_mul]
        exact hy
      have hy₂ : |(y : ℝ)| ≤ 2 * n := by linarith only [hy, hn₁]
      let R := ‖point z‖ ^ β
      let b := (B * A) * R
      have hb : 0 < b := mul_pos (mul_pos hB hA) (Real.rpow_pos_of_pos (hn₀.trans_le hnlen) _)
      have htail (x : ℝ) (hx : 1 ≤ x) :
          P {ω | b * x ^ 2 < |(passageTime ω 0 z : ℝ) - μ.1 (point z)|} ≤
            ENNReal.ofReal (Real.exp (-x)) := by
        rw [htransport, norm_point_vtx_eq_mul_slopeCost μ n hn y]
        have hscale : envelopeB μ (1 / 10) 1 n t ≤ A * R :=
          (hscales t ht n hn₁).2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hn₀.le hnlen hβ) hA.le)
        have hthreshold : B * x ^ 2 * envelopeB μ (1 / 10) 1 n t ≤ b * x ^ 2 := by
          calc
            _ ≤ B * x ^ 2 * (A * R) := mul_le_mul_of_nonneg_left hscale (by positivity)
            _ = _ := by dsimp only [b]; ring
        exact (measure_mono (fun _ hω => hthreshold.trans_lt hω)).trans (hscTail n hn y hy₂ x hx)
      obtain ⟨hvar, hmean⟩ :=
        hmoments (CurvatureVariance.Infra.FPP.measurable_passageTime_real 0 z) hb htail
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hKx : b * x ^ 2 ≤ (K * b) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb.le hK) (sq_nonneg _)
        have hthreshold : (K * b) * x ^ 2 = K * (B * A) * x ^ 2 * R := by dsimp only [b]; ring
        exact (measure_mono (fun _ hω => hKx.trans_lt (hthreshold.trans_lt hω))).trans (htail x hx)
      · simpa only [b, mul_assoc] using hvar
      · simpa only [b, mul_assoc] using hmean
    refine ⟨?_, h2⟩
    obtain ⟨C, hC, h⟩ := h2 p₀ c₀ hp₀ hc₀ htan₀
    exact ⟨C, 1 / (4 * p₀ - 2), hC, (powFluc_exponent p₀ hp₀).1, h⟩

end FPPLattice.Provider

end
