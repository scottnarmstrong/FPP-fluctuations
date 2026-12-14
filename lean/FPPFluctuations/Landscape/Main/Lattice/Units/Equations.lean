module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The continuity and normalization of the physical units in ls:863–873. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance

private theorem units_normalization (k s : ℝ) (hk : 0 < k) (hs : 0 < s) :
    let a := (2 * s ^ 2 / k ^ 2) ^ ((1 : ℝ) / 3)
    let b := k * a ^ 2 / 2
    k * a ^ 2 / (2 * b) = 1 ∧ s ^ 2 * a / b ^ 2 = 2 ∧
      ∀ a' b' : ℝ, 0 < a' → 0 < b' →
        k * a' ^ 2 / (2 * b') = 1 → s ^ 2 * a' / b' ^ 2 = 2 →
        a' = a ∧ b' = b := by
  intro a b
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hcub : a ^ 3 = 2 * s ^ 2 / k ^ 2 := by
    change ((2 * s ^ 2 / k ^ 2) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = _
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have normalization_product : k ^ 2 * a ^ 3 = 2 * s ^ 2 := by
    rw [hcub]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · apply (div_eq_iff (by positivity : 2 * b ≠ 0)).2
    dsimp [b]
    ring
  · apply (div_eq_iff (pow_ne_zero _ hb.ne')).2
    dsimp [b]
    calc
      s ^ 2 * a = (k ^ 2 * a ^ 3) * a / 2 := by rw [normalization_product]; ring
      _ = 2 * (k * a ^ 2 / 2) ^ 2 := by ring
  · intro a' b' ha' hb' h₁ h₂
    have hb'eq : b' = k * a' ^ 2 / 2 := by
      have h := (div_eq_iff (by positivity : 2 * b' ≠ 0)).1 h₁
      linarith only [h]
    have heq : s ^ 2 * a' = (k ^ 2 * a' ^ 3 / 2) * a' := calc
      _ = 2 * b' ^ 2 := (div_eq_iff (pow_ne_zero _ hb'.ne')).1 h₂
      _ = _ := by rw [hb'eq]; ring
    have hcancel := mul_right_cancel₀ ha'.ne' heq
    have ha'cub : a' ^ 3 = 2 * s ^ 2 / k ^ 2 := by
      apply (eq_div_iff (pow_ne_zero _ hk.ne')).2
      linear_combination -2 * hcancel
    have ha'eq : a' = a := by
      change a' = (2 * s ^ 2 / k ^ 2) ^ ((1 : ℝ) / 3)
      rw [← ha'cub, ← Real.rpow_natCast_mul ha'.le]
      norm_num
    exact ⟨ha'eq, by rw [hb'eq, ha'eq]⟩

/-- The two units are continuous and uniquely solve both normalization equations. -/
theorem km4_units
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Continuous (fun θ => (U θ).transverse) ∧ Continuous (fun θ => (U θ).height) ∧
    ∀ θ : Slope, let a := (U θ).transverse; let b := (U θ).height
      slopeCurvature g θ * a ^ 2 / (2 * b) = 1 ∧ σ θ ^ 2 * a / b ^ 2 = 2 ∧
      ∀ a' b' : ℝ, 0 < a' → 0 < b' →
        slopeCurvature g θ * a' ^ 2 / (2 * b') = 1 → σ θ ^ 2 * a' / b' ^ 2 = 2 →
        a' = a ∧ b' = b := by
  intro U
  have hk : Continuous (slopeCurvature g) :=
    (g.2.continuous_iteratedDeriv' 2).comp continuous_subtype_val
  have hbase : Continuous (fun θ => 2 * σ θ ^ 2 / slopeCurvature g θ ^ 2) :=
    (continuous_const.mul (hσ.1.pow 2)).div (hk.pow 2) (fun θ => pow_ne_zero _ (hg₂ θ).ne')
  have ha : Continuous (fun θ => (U θ).transverse) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 : ℝ) / 3)).comp hbase
  have hb : Continuous (fun θ => (U θ).height) :=
    (hk.mul (ha.pow 2)).div_const 2
  exact ⟨ha, hb, fun θ => units_normalization _ _ (hg₂ θ) (hσ.2.1 θ)⟩

end FPPFluctuations.Landscape.Lattice
