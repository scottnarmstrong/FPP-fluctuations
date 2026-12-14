module

public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! Finite transverse covers and their measure bounds for characteristic rectangles. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory Set
open scoped ENNReal

/-- Adjacent closed intervals of width `w` cover any interval of length below `N * w`. -/
theorem km4_walk_interval_cover {N : ℕ} {b x L w : ℝ} (hw : 0 < w)
    (hL : L < N * w) (hb : b ≤ x) (hx : x ≤ b + L) :
    ∃ i : Fin N, b + (i : ℕ) * w ≤ x ∧ x ≤ b + (i : ℕ) * w + w := by
  let r := (x - b) / w
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hb) hw.le
  have hrN : r < N := (div_lt_iff₀ hw).2 (by linarith only [hx, hL])
  have hi := Nat.floor_le hr
  have hiN : ⌊r⌋₊ < N := by exact_mod_cast hi.trans_lt hrN
  have hl := (le_div_iff₀ hw).mp hi
  have hu := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one r)
  rw [add_mul, one_mul] at hu
  exact ⟨⟨⌊r⌋₊, hiN⟩, by linarith only [hl], by linarith only [hu]⟩

/-- Union bound for a finite cover with a common tail estimate, using outer measure. -/
theorem km4_walk_measure_cover {α : Type*} [MeasurableSpace α] (P : Measure α)
    {N : ℕ} {A : Set α} (B : Fin N → Set α) {p : ℝ}
    (hAB : A ⊆ ⋃ i, B i) (hB : ∀ i, P (B i) ≤ ENNReal.ofReal p) :
    P A ≤ ENNReal.ofReal (N * p) := by
  calc
    P A ≤ P (⋃ i, B i) := measure_mono hAB
    _ ≤ ∑ i, P (B i) := measure_iUnion_fintype_le P B
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal p := Finset.sum_le_sum fun i _ => hB i
    _ = ENNReal.ofReal (N * p) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      simp only [nsmul_eq_mul]

end FPPFluctuations.Landscape.Lattice
