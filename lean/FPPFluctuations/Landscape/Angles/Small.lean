module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real random variables that are small, or bounded, in probability along a sequence of scales
(used in the proof of landscape.tex, Corollary 10.3). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Angles

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Convergence to zero in probability along the positive integers. -/
def AnglesSmall (P : Measure Ω) (X : ℕ+ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P {w | ε < |X n w|} ≤ ENNReal.ofReal ε

/-- Boundedness in probability for all large positive integers. -/
def AnglesBounded (P : Measure Ω) (X : ℕ+ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P {w | M < |X n w|} ≤ ENNReal.ofReal ε

variable {P : Measure Ω} {X Y : ℕ+ → Ω → ℝ}

theorem AnglesSmall.congr' (hX : AnglesSmall P X) (h : ∀ᶠ n in atTop, X n = Y n) :
    AnglesSmall P Y := fun ε hε => by
  filter_upwards [hX ε hε, h] with n h₁ h₂
  rwa [← h₂]

theorem AnglesSmall.neg (hX : AnglesSmall P X) : AnglesSmall P (fun n w => -X n w) :=
  fun ε hε => by simpa only [abs_neg] using hX ε hε

theorem AnglesSmall.add (hX : AnglesSmall P X) (hY : AnglesSmall P Y) :
    AnglesSmall P (fun n w => X n w + Y n w) := fun ε hε => by
  filter_upwards [hX (ε / 2) (half_pos hε), hY (ε / 2) (half_pos hε)] with n h₁ h₂
  calc
    _ ≤ P ({w | ε / 2 < |X n w|} ∪ {w | ε / 2 < |Y n w|}) := by
      apply measure_mono
      intro w hw
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h hw
      linarith only [h.1, h.2, hw, abs_add_le (X n w) (Y n w)]
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem AnglesSmall.sub (hX : AnglesSmall P X) (hY : AnglesSmall P Y) :
    AnglesSmall P (fun n w => X n w - Y n w) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

theorem anglesSmall_const {a : ℕ+ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    AnglesSmall P (fun n _ => a n) := fun ε hε => by
  filter_upwards [(Metric.tendsto_nhds.mp ha) ε hε] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  have : {w : Ω | ε < |a n|} = ∅ := eq_empty_of_forall_notMem fun _ h => lt_asymm h hn
  rw [this, measure_empty]
  exact bot_le

/-- A null sequence of constants times a bounded sequence is small. -/
theorem AnglesBounded.mul_small (hX : AnglesBounded P X) {a : ℕ+ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) : AnglesSmall P (fun n w => a n * X n w) := fun ε hε => by
  obtain ⟨M, hM, hX⟩ := hX ε hε
  filter_upwards [hX, (Metric.tendsto_nhds.mp ha) (ε / M) (div_pos hε hM)] with n h₁ h₂
  refine (measure_mono fun w hw => ?_).trans h₁
  rw [Real.dist_eq, sub_zero] at h₂
  by_contra h
  simp only [mem_ofPred_eq, not_lt] at h hw
  rw [abs_mul] at hw
  have := mul_le_mul h₂.le h (abs_nonneg _) (div_pos hε hM).le
  rw [div_mul_cancel₀ _ hM.ne'] at this
  exact hw.not_ge this

theorem AnglesBounded.sub_small (hX : AnglesBounded P X) (hY : AnglesSmall P Y) :
    AnglesBounded P (fun n w => X n w - Y n w) := fun ε hε => by
  obtain ⟨M, hM, hX⟩ := hX (ε / 2) (half_pos hε)
  refine ⟨M + ε / 2, by positivity, ?_⟩
  filter_upwards [hX, hY (ε / 2) (half_pos hε)] with n h₁ h₂
  calc
    _ ≤ P ({w | M < |X n w|} ∪ {w | ε / 2 < |Y n w|}) := by
      apply measure_mono
      intro w hw
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h hw
      linarith only [h.1, h.2, hw, abs_sub (X n w) (Y n w)]
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FPPFluctuations.Landscape.Angles

end
