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
public import FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.CorTime
public import Mathlib.Data.EReal.Operations
import FPPFluctuations.Lattice.CorIncrement.Bounds
import FPPFluctuations.Lattice.Convex.Strict
import FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Provider for
`FPPLattice.integral_sq_sub_stripFlatCost_le_of_curvature_of_atom_lt_half`
(lattice.tex:67-70,95-106; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

private theorem ereal_iInf_add_coe {ι : Type*} (A : ι → EReal) (c : ℝ) :
    ⨅ z, (A z + (c : EReal)) = (⨅ z, A z) + (c : EReal) := by
  have hcancel : ∀ x : EReal, x + (c : EReal) + ((-c : ℝ) : EReal) = x := fun x => by
    rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  refine le_antisymm ?_ (le_iInf fun z => add_le_add_left (iInf_le _ _) _)
  have h : (⨅ z, (A z + (c : EReal))) + ((-c : ℝ) : EReal) ≤ ⨅ z, A z :=
    le_iInf fun z => (add_le_add_left (iInf_le _ z) _).trans_eq (hcancel _)
  calc ⨅ z, (A z + (c : EReal))
      = (⨅ z, (A z + (c : EReal))) + ((-c : ℝ) : EReal) + (c : EReal) := by
        rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    _ ≤ (⨅ z, A z) + (c : EReal) := add_le_add_left h _

theorem integral_sq_sub_stripFlatCost_le_of_curvature_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (a b₀ δ K r : ℝ) (_ha : 0 < a) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1) (_hr : 0 < r)
    (_hcurv : ∀ u : ℝ, |u| ≤ r →
      |slopeCost μ (t₀ + u) - slopeCost μ t₀ - b₀ * u - a * u ^ 2| ≤ K * |u| ^ (2 + δ))
    (α L : ℝ) (hα : 0 < α) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t - t₀| ≤ L * (n : ℝ) ^ (-α) →
      ∀ ζ₁ ζ₂ : ℝ, (∀ x y : ℝ, ζ₁ * x + ζ₂ * y ≤ μ.1 (pt2 x y)) →
        ζ₁ + ζ₂ * t = slopeCost μ t →
        let flat : ℤ → Config 1 → EReal := fun i ω =>
          ⨅ z : ℤ, (corTime 0 0 n ω (vtx 0 i) (vtx n z) : EReal) -
            ((ζ₁ * n + ζ₂ * ((z : ℝ) - i) : ℝ) : EReal)
        ∀ i j : ℤ,
          (∀ᵐ ω ∂P, ∃ u v : ℝ, flat i ω = (u : EReal) ∧ flat j ω = (v : EReal)) ∧
          Integrable (fun ω => ((flat i ω).toReal - (flat j ω).toReal) ^ 2) P ∧
          (∫ ω, ((flat i ω).toReal - (flat j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| :=
  by
    obtain ⟨κ, hκ, hsub⟩ := exists_abs_subgradient_le_of_strictConvex μ
      (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) 2
    obtain ⟨C, hC, hinc⟩ := integral_sq_sub_corLinearExit_le F hexp hatom P hP μ hμ κ hκ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (((tendsto_rpow_neg_atTop hα).comp
      tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds (inv_pos.mpr hL)))
    refine ⟨C, hC, max 2 N₁, fun n hn t ht ζ₁ ζ₂ hζ hζt => ?_⟩
    intro flat i j
    have hn2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (le_max_left _ _).trans hn
    have htt : |t| ≤ 2 := by
      have h1 : L * (n : ℝ) ^ (-α) ≤ 1 := by
        have := hN₁ n ((le_max_right _ _).trans hn)
        simp only [Function.comp_apply] at this
        calc L * (n : ℝ) ^ (-α) ≤ L * L⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ hL.ne'
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    have hvert : corVertical μ 0 = μ.1 (pt2 0 1) := by
      rw [corVertical]
      congr 1
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change ((0 - 0 * 1 : ℤ) : ℝ) = 0
        simp
      · apply PiLp.ext
        intro l
        change ((1 : ℤ) : ℝ) = 1
        simp
    have hq : |ζ₂| ≤ corVertical μ 0 - κ := by
      rw [hvert]
      refine hsub t htt ζ₂ fun s => ?_
      have := hζ 1 s
      rw [mul_one] at this
      change ζ₁ + ζ₂ * s ≤ slopeCost μ s at this
      linarith
    have hflat : ∀ k : ℤ, ∀ ω, flat k ω =
        corLinearExit 0 n ζ₂ k ω + ((-(ζ₁ * n) : ℝ) : EReal) := fun k ω => by
      simp only [flat, corLinearExit, corExit, corVtx, zero_mul, sub_zero]
      rw [← ereal_iInf_add_coe]
      refine iInf_congr fun z => ?_
      rw [sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
      congr 3
      ring
    obtain ⟨hfin, hint, hbound⟩ := hinc 0 n (by norm_num) hn2 ζ₂ hq i j
    have hae : (fun ω => ((flat i ω).toReal - (flat j ω).toReal) ^ 2) =ᵐ[P]
        fun ω => ((corLinearExit 0 n ζ₂ i ω).toReal - (corLinearExit 0 n ζ₂ j ω).toReal) ^ 2 := by
      filter_upwards [hfin] with ω ⟨u, v, hu, hv⟩
      rw [hflat i ω, hflat j ω, hu, hv, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe,
        EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
      ring
    refine ⟨?_, hint.congr hae.symm, (integral_congr_ae hae).trans_le hbound⟩
    filter_upwards [hfin] with ω ⟨u, v, hu, hv⟩
    exact ⟨u + -(ζ₁ * n), v + -(ζ₁ * n), by rw [hflat, hu, ← EReal.coe_add],
      by rw [hflat, hv, ← EReal.coe_add]⟩

end FPPLattice.Provider

end
