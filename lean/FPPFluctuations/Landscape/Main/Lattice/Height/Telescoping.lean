module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cancel the interior terms in the continuation-length average (ls:1062–1069). -/

public section

namespace FPPFluctuations.Landscape.Lattice

theorem km4_mean_telescoping (M j L : ℕ) (_hj : 0 < j) (_hjM : j < M)
    (f : ℕ → ℝ) (ψ E : ℝ) (_hE : 0 ≤ E)
    (_hf : ∀ i ∈ Finset.Ico M (2 * M), |f (i * L) - (i * L : ℕ) * ψ| ≤ E) :
    |(∑ m ∈ Finset.Ico M (2 * M - j), (f ((m + j) * L) - f (m * L))) /
        ((M - j : ℕ) : ℝ) - (j * L : ℕ) * ψ| ≤ 2 * j * E / (M - j : ℕ) := by
  let e (i : ℕ) := f (i * L) - (i * L : ℕ) * ψ
  let s := Finset.Ico M (2 * M - j)
  let A := ∑ m ∈ s, (e (m + j) - e m)
  have hc : s.card = M - j := by
    rw [show s = Finset.Ico M (2 * M - j) from rfl, Nat.card_Ico]
    omega
  have hd : (0 : ℝ) < ((M - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : (∑ m ∈ s, (f ((m + j) * L) - f (m * L))) =
      A + ((M - j : ℕ) : ℝ) * ((j * L : ℕ) * ψ) := by
    have hh (m : ℕ) : f ((m + j) * L) - f (m * L) =
        (e (m + j) - e m) + (j * L : ℕ) * ψ := by
      simp only [e, Nat.cast_mul, Nat.cast_add]
      ring
    simp only [hh, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc, A]
  have hshift : (∑ m ∈ s, e (m + j)) = ∑ m ∈ Finset.Ico (M + j) (2 * M), e m := by
    rw [show s = Finset.Ico M (2 * M - j) from rfl, Finset.sum_Ico_add',
      Nat.sub_add_cancel (by omega : j ≤ 2 * M)]
  have heq : A = (∑ m ∈ Finset.Ico (2 * M - j) (2 * M), e m) -
      ∑ m ∈ Finset.Ico M (M + j), e m := by
    dsimp only [A]
    rw [Finset.sum_sub_distrib, hshift]
    have h₁ := Finset.sum_Ico_consecutive e (show M ≤ M + j by omega)
      (show M + j ≤ 2 * M by omega)
    have h₂ := Finset.sum_Ico_consecutive e (show M ≤ 2 * M - j by omega)
      (show 2 * M - j ≤ 2 * M by omega)
    change (∑ m ∈ _ , e m) - (∑ m ∈ Finset.Ico M (2 * M - j), e m) = _
    linarith only [h₁, h₂]
  have hb (a b : ℕ) (ha : M ≤ a) (hb : b ≤ 2 * M) (hcard : b - a = j) :
      |∑ i ∈ Finset.Ico a b, e i| ≤ (j : ℝ) * E := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico a b, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico a b, E := Finset.sum_le_sum fun i hi => by
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
        exact _hf i (Finset.mem_Ico.mpr ⟨ha.trans hl, hu.trans_le hb⟩)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, hcard]
  have herr : |A| ≤ 2 * j * E := by
    rw [heq]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ (j : ℝ) * E + (j : ℝ) * E :=
        add_le_add (hb _ _ (by omega) le_rfl (by omega))
          (hb _ _ le_rfl (by omega) (by omega))
      _ = _ := by ring
  change |(∑ m ∈ s, _) / _ - _| ≤ _
  rw [hs, add_div, mul_comm (((M - j : ℕ) : ℝ)), mul_div_cancel_right₀ _ hd.ne',
    add_sub_cancel_right, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right herr hd.le

end FPPFluctuations.Landscape.Lattice
