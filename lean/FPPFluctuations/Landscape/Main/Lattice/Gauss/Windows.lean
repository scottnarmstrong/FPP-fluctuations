module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Scale comparisons for fixed price-test windows inside the growing native window
of ls:827–833. -/

public section

open Filter FPPLattice

namespace FPPFluctuations.Landscape.Lattice

private theorem gauss_tendsto_native_size :
    Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ) ^ 20) atTop atTop :=
  (tendsto_pow_atTop (by decide : (20 : ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

/-- The cutoff for a fixed number of sites and a fixed radius is uniform over all native
widths between the chart bounds. The source gap exponent is reduced to absorb the upper
chart constant. -/
theorem km4_gauss_native_window {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (j : ℕ+) (R : ℝ) :
    ∀ᶠ k : ℕ+ in atTop,
      let n : ℝ := ((k : ℕ) : ℝ) ^ 20
      let V := n ^ (a / 20)
      ∀ W : ℝ, c * n ^ ((2 : ℝ) / 3) ≤ W → W ≤ C * n ^ ((2 : ℝ) / 3) →
        (j : ℕ) ≤ V ∧ R * n ^ ((2 : ℝ) / 3) ≤ V * W ∧
          n ^ (-a) * W ≤ n ^ ((2 : ℝ) / 3 - a / 2) := by
  have hV := (tendsto_rpow_atTop (show 0 < a / 20 by positivity)).comp gauss_tendsto_native_size
  have hG := (tendsto_rpow_atTop (show 0 < a / 2 by positivity)).comp gauss_tendsto_native_size
  filter_upwards [hV.eventually (eventually_ge_atTop ((j : ℕ) : ℝ)),
    hV.eventually (eventually_ge_atTop (R / c)), hG.eventually (eventually_ge_atTop C)]
    with k hj hR hC
  dsimp only at *
  let n : ℝ := ((k : ℕ) : ℝ) ^ 20
  have hn : 0 < n := by positivity
  intro W hlo hhi
  refine ⟨hj, ?_, ?_⟩
  · have hR' : R ≤ n ^ (a / 20) * c := (div_le_iff₀ hc).mp hR
    calc
      R * n ^ ((2 : ℝ) / 3) ≤ (n ^ (a / 20) * c) * n ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hR' (by positivity)
      _ = n ^ (a / 20) * (c * n ^ ((2 : ℝ) / 3)) := mul_assoc _ _ _
      _ ≤ n ^ (a / 20) * W := mul_le_mul_of_nonneg_left hlo (by positivity)
  · calc
      n ^ (-a) * W ≤ n ^ (-a) * (C * n ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ ≤ n ^ (-a) * (n ^ (a / 2) * n ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
      _ = n ^ ((2 : ℝ) / 3 - a / 2) := by
        rw [← Real.rpow_add hn, ← Real.rpow_add hn]
        congr 1
        ring

/-- The native error rate after using the upper chart bound on the height scale. -/
theorem km4_gauss_native_error {n Q C b : ℝ} (hn : 0 < n) (hC : 0 ≤ C)
    (hQ : Q ≤ b * n ^ ((1 : ℝ) / 3)) (β : ℝ) :
    C * n ^ (-β) * Q ≤ C * b * n ^ ((1 : ℝ) / 3 - β) := by
  calc
    C * n ^ (-β) * Q ≤ C * n ^ (-β) * (b * n ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = C * b * (n ^ (-β) * n ^ ((1 : ℝ) / 3)) := by ring
    _ = _ := by rw [← Real.rpow_add hn, neg_add_eq_sub]

end FPPFluctuations.Landscape.Lattice
