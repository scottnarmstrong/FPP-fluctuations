module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CurvatureVariance.Infra.FPP.Model
import FPPFluctuations.Landscape.Main.Lattice.Move.ShortPaths
import FPPFluctuations.Landscape.Main.Lattice.Point.Tails

/-! Moments of the centred passage time to the site nearest the characteristic line, uniform
in the length and the slope (landscape.tex lines 141–146 and 789–795). -/

public section

namespace FPPFluctuations.Landscape.AiryRow

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice FPPCurvature
open FPPFluctuations.Landscape.Lattice
open scoped ENNReal NNReal

private theorem norm_point_vtx_le (n : ℕ) (y : ℤ) (hy : |(y : ℝ)| ≤ 2 * n) :
    ‖point (vtx n y)‖ ≤ 3 * n := by
  have hsq : ‖point (vtx n y)‖ ^ 2 = (n : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
    simp [vtx, transversePoint, Real.norm_eq_abs, sq_abs]
  have hysq : (y : ℝ) ^ 2 ≤ (2 * n) ^ 2 := by
    rw [← sq_abs (y : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  nlinarith only [hsq, hysq, hn, norm_nonneg (point (vtx n y))]

private theorem norm_point_round_le (n : ℕ+) (θ : Slope) :
    ‖point (vtx (n : ℕ) (round ((θ : ℝ) * (n : ℕ))))‖ ≤ 3 * (n : ℕ) := by
  apply norm_point_vtx_le
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hr := abs_le.mp (abs_sub_round ((θ : ℝ) * (n : ℕ)))
  have h₁ := mul_le_mul_of_nonneg_right θ.2.1 (zero_le_one.trans hn)
  have h₂ := mul_le_mul_of_nonneg_right θ.2.2 (zero_le_one.trans hn)
  exact abs_le.mpr ⟨by linarith only [hr.2, h₁, hn], by linarith only [hr.1, h₂, hn]⟩

/-- Every absolute moment of the normalized centred passage time is bounded uniformly in the
length, the slope and the height unit, once the unit is bounded below. -/
theorem airyRow_point_moments (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : PtNorm 1) (hg : IsTimeConstant P g) {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : 0 < p) :
    ∃ M : ℝ≥0, ∀ (n : ℕ+) (θ : Slope) (b : ℝ), c ≤ b →
      ∫⁻ w, ENNReal.ofReal (|((passageTime w 0 (vtx (n : ℕ) (round ((θ : ℝ) * (n : ℕ)))) : ℝ) -
        g.1 (point (vtx (n : ℕ) (round ((θ : ℝ) * (n : ℕ)))))) /
          (b * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))| ^ p) ∂P ≤ M := by
  obtain ⟨⟨c', C, β, hc', hC, hβ, htail⟩, -⟩ := km4_point_and_strip_tails F P hU hP g hg
  obtain ⟨L, hL, hmom⟩ := km4_move_moment_of_tail P (a := 1) one_pos hc' hC hβ hp
  let D := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨Real.toNNReal ((L * (D / c)) ^ p), fun n θ b hb => ?_⟩
  let v := vtx (n : ℕ) (round ((θ : ℝ) * (n : ℕ)))
  let N := ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hN : 0 < N := Real.rpow_pos_of_pos hn _
  have hb₀ : 0 < b := hc.trans_le hb
  have hv : (0 : Vertex 1) ≠ v := fun h => by
    have h₀ : (0 : ℤ) = ((n : ℕ) : ℤ) := congrArg Prod.fst h
    exact n.pos.ne (by exact_mod_cast h₀)
  have hroot : ‖point v‖ ^ ((1 : ℝ) / 3) ≤ D * N := by
    rw [← Real.mul_rpow (by norm_num) hn.le]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_point_round_le n θ) (by norm_num)
  refine hmom (B := D / c) (by positivity)
    (X := fun w => |((passageTime w 0 v : ℝ) - g.1 (point v)) / (b * N)|)
    (continuous_abs.measurable.comp
      (((measurable_passageTime_real 0 v).sub_const _).div_const _))
    (fun _ => abs_nonneg _) fun z hz => ?_
  refine (measure_mono fun w hw => ?_).trans (htail 0 v hv z hz)
  change z * ‖point (v - 0)‖ ^ ((1 : ℝ) / 3) < |(passageTime w 0 v : ℝ) - g.1 (point (v - 0))|
  change D / c * z ^ (1 : ℝ) < |((passageTime w 0 v : ℝ) - g.1 (point v)) / (b * N)| at hw
  rw [Real.rpow_one, abs_div, abs_of_pos (mul_pos hb₀ hN), lt_div_iff₀ (mul_pos hb₀ hN)] at hw
  rw [sub_zero]
  refine lt_of_le_of_lt ?_ hw
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  calc
    z * ‖point v‖ ^ ((1 : ℝ) / 3) ≤ z * (D * N) := mul_le_mul_of_nonneg_left hroot hz₀
    _ = D / c * z * (c * N) := by field_simp
    _ ≤ D / c * z * (b * N) := by gcongr

end FPPFluctuations.Landscape.AiryRow

end
