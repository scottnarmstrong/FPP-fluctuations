module

public import FPPFluctuations.Frozen.Landscape.Defs.HolderNorm

/-! Compact spatial Hölder classes and a pointwise form of their norm bound (ls:244–249). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

/-- The spatial output class used by the later rank estimate (ls:245–249). -/
def holderClass (A : Set.Ici (1 : ℝ)) (γ m : ℝ) : Set C(ℝ, ℝ) :=
  {h | (∀ y : ℝ, h y ≤ (A : ℝ) - y ^ 2 / (A : ℝ)) ∧
    ∀ k : ℤ, holderNorm γ k h ≤ ENNReal.ofReal ((A : ℝ) * (1 + |(k : ℝ)|) ^ m)}

/-- Pairing every sup-norm site with every difference quotient retains the full norm bound. -/
theorem single_holderNorm_le_iff (γ : ℝ) (k : ℤ) (f : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    holderNorm γ k f ≤ ENNReal.ofReal B ↔
      ∀ z x y : Icc (k : ℝ) (k + 1), |f z| + |f x - f y| / |(x : ℝ) - y| ^ γ ≤ B := by
  let I := Icc (k : ℝ) (k + 1)
  let a : I → ℝ≥0∞ := fun z => ENNReal.ofReal |f z|
  let d : I → I → ℝ≥0∞ := fun x y => ENNReal.ofReal (|f x - f y| / |(x : ℝ) - y| ^ γ)
  let D := ⨆ x : I, ⨆ y : I, ⨆ _ : x ≠ y, d x y
  let : Nonempty I := ⟨⟨k, le_rfl, le_add_of_nonneg_right zero_le_one⟩⟩
  have hd (x y : I) (h : x = y) : d x y = 0 := by
    subst y
    simp [d]
  have hsum (z x y : I) :
      a z + d x y = ENNReal.ofReal (|f z| + |f x - f y| / |(x : ℝ) - y| ^ γ) := by
    exact (ENNReal.ofReal_add (abs_nonneg _) (div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (abs_nonneg _) _))).symm
  change (⨆ z, a z) + D ≤ ENNReal.ofReal B ↔ _
  constructor
  · intro h z x y
    rw [← ENNReal.ofReal_le_ofReal_iff hB, ← hsum]
    refine (add_le_add (le_iSup a z) ?_).trans h
    by_cases hxy : x = y
    · rw [hd x y hxy]
      exact zero_le
    · exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy le_rfl))
  · intro h
    rw [ENNReal.iSup_add]
    apply iSup_le
    intro z
    dsimp only [D]
    simp only [ENNReal.add_iSup]
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    by_cases hxy : x = y
    · subst y
      simp only [ne_eq, not_true_eq_false, iSup_false, bot_eq_zero, add_zero]
      have hz := ENNReal.ofReal_le_ofReal (h z x x)
      rw [← hsum, hd x x rfl, add_zero] at hz
      exact hz
    · let : Nonempty (x ≠ y) := ⟨hxy⟩
      rw [ENNReal.add_iSup]
      exact iSup_le fun _ => (hsum z x y).trans_le (ENNReal.ofReal_le_ofReal (h z x y))

end FPPFluctuations.Landscape.Single
