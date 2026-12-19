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
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleB
public import Mathlib.Probability.Moments.Variance
import FPPFluctuations.Lattice.ScMain.Finishing
import FPPFluctuations.Lattice.ScScale.Decay
import FPPFluctuations.Lattice.ScScale.Envelope
import FPPFluctuations.Lattice.ScScale.Testing
import FPPFluctuations.Lattice.ThmD

/-! Provider for
`FPPLattice.measure_abs_passageTime_sub_gt_le_scaleB_of_atom_lt_half`
(scales.tex:90-105; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

theorem measure_abs_passageTime_sub_gt_le_scaleB_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * scaleB μ ρ n ((y : ℝ) / n) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
        evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
            ENNReal.ofReal ((C * scaleB μ ρ n ((y : ℝ) / n)) ^ 2) ∧
          (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ≤
            C * scaleB μ ρ n ((y : ℝ) / n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
        scaleB μ ρ n t ≤ ε * Real.sqrt n :=
  by
    have hB : ∀ s t : ℝ, scaleB μ ρ s t = envelopeB μ ρ 1 s t := fun s t => by
      simp only [scaleB, envelopeB, scaleRA_one]
    obtain ⟨c₀, C₀, hc₀, -, hpos⟩ := envelopeB_bounds μ hρ hρ'.le
    have hBnn : ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
        0 ≤ envelopeB μ ρ 1 n ((y : ℝ) / n) := fun n hn y hy => by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ht : |(y : ℝ) / n| ≤ 4 := by
        rw [abs_div, Nat.abs_cast, div_le_iff₀ (by linarith)]; linarith
      have := (hpos _ ht 1 n le_rfl hn').1
      exact le_trans (by positivity) this
    obtain ⟨C₁, hC₁, htail⟩ :=
      measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
    obtain ⟨C₂, hC₂, hmom⟩ :=
      passageTime_moments_le_envelopeB_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_, ?_, ?_⟩
    · intro n hn y hy x hx
      refine (measure_mono fun ω hω => ?_).trans (htail n hn y hy x hx)
      simp only [mem_ofPred_eq, hB] at hω ⊢
      refine lt_of_le_of_lt ?_ hω
      have := hBnn n hn y hy
      gcongr
      exact le_max_left _ _
    · intro n hn y hy
      obtain ⟨hv, hm⟩ := hmom n hn y hy
      have := hBnn n hn y hy
      rw [hB]
      refine ⟨hv.trans (ENNReal.ofReal_le_ofReal ?_), hm.trans ?_⟩
      · gcongr; exact le_max_right _ _
      · gcongr; exact le_max_right _ _
    · intro ε hε
      obtain ⟨s₀, -, hs⟩ := envelopeB_le_mul_sqrt μ
        (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) hρ hρ' hε
      refine ⟨⌈s₀⌉₊, fun n hn t ht => ?_⟩
      rw [hB]
      exact (hs n ((Nat.le_ceil s₀).trans (by exact_mod_cast hn)) t (by linarith)).2

end FPPLattice.Provider

end
