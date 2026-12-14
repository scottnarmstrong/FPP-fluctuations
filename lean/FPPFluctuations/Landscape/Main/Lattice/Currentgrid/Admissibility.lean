module

public import FPPFluctuations.Landscape.Main.Lattice.Currentgrid.RoundedLayers
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Interval.Finset.Nat
import FPPFluctuations.Landscape.Main.Lattice.Grid.Ratio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two lengths in the current's averaging interval are simultaneously admissible (ls:990). -/

public section

open Filter FPPCurvature
open scoped Topology

namespace FPPFluctuations.Landscape.Lattice

private noncomputable def gridBase (n : ℕ+) : ℝ := ((nearestPowerBase n : ℕ) : ℝ)

private theorem gridBase_pos (n : ℕ+) : 0 < gridBase n :=
  Nat.cast_pos.mpr (nearestPowerBase n).2

private theorem current_grid_index_atTop :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop_atTop.mpr fun m => ⟨⟨m + 1, Nat.succ_pos m⟩, ?_⟩
  intro n hn
  exact (Nat.le_succ m).trans (show m + 1 ≤ (n : ℕ) from hn)

private theorem current_grid_power_lower :
    ∀ᶠ n : ℕ+ in atTop, ((n : ℕ) : ℝ) / 2 ≤ gridBase n ^ 20 := by
  filter_upwards [km4_nearest_power_ratio.eventually (eventually_gt_nhds
    (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
  have hn_pos : 0 < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.2
  change (1 / 2 : ℝ) < gridBase n ^ 20 / (n : ℕ) at hn
  have h := (lt_div_iff₀ hn_pos).mp hn
  linarith only [h]

private theorem current_grid_base_atTop : Tendsto gridBase atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [current_grid_power_lower,
    current_grid_index_atTop.eventually (eventually_ge_atTop (2 * b ^ 20 + 1))] with n hp hn
  by_contra! h
  have hb := pow_le_pow_left₀ (gridBase_pos n).le h.le 20
  change 2 * b ^ 20 + 1 ≤ ((n : ℕ) : ℝ) at hn
  linarith only [hp, hn, hb]

private theorem current_grid_mesh_tendsto :
    Tendsto (fun n : ℕ+ => gridBase n ^ 19 / (n : ℕ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ+ => (gridBase n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp current_grid_base_atTop
  have hratio : Tendsto (fun n : ℕ+ => gridBase n ^ 20 / (n : ℕ)) atTop (𝓝 1) :=
    km4_nearest_power_ratio
  have hprod : Tendsto (fun n : ℕ+ => gridBase n ^ 20 / (n : ℕ) * (gridBase n)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hratio.mul hinv
  refine hprod.congr fun n => ?_
  rw [show (20 : ℕ) = 19 + 1 by decide, pow_succ]
  field_simp [(gridBase_pos n).ne']

private noncomputable def scaledCut (t : Set.Ioi (0 : ℝ)) (n : ℕ+) : ℝ :=
  (currentCutLayers n t : ℝ) * gridBase n ^ 19 / (n : ℕ)

private theorem current_grid_rounding_bounds (n : ℕ+) (t : Set.Ioi (0 : ℝ)) :
    (t : ℝ) - gridBase n ^ 19 / (n : ℕ) / 2 ≤ scaledCut t n ∧
      scaledCut t n ≤ (t : ℝ) + gridBase n ^ 19 / (n : ℕ) / 2 := by
  let L := gridBase n ^ 19
  let a := (n : ℕ) * (t : ℝ) / L
  let j : ℝ := currentCutLayers n t
  have hL : 0 < L := pow_pos (gridBase_pos n) _
  have hn : 0 < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.2
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hn.le t.2.le) hL.le
  have hau : 0 ≤ a + 1 / 2 := add_nonneg ha (by norm_num)
  have hu : j ≤ a + 1 / 2 := Nat.floor_le hau
  have hl : a + 1 / 2 < j + 1 := Nat.lt_floor_add_one _
  have hmul : a * L = (n : ℕ) * (t : ℝ) := div_mul_cancel₀ _ hL.ne'
  have hu' := mul_le_mul_of_nonneg_right hu hL.le
  have hl' := mul_le_mul_of_nonneg_right hl.le hL.le
  rw [add_mul, hmul] at hu'
  rw [add_mul, add_mul, hmul, one_mul] at hl'
  change (t : ℝ) - L / (n : ℕ) / 2 ≤ j * L / (n : ℕ) ∧
    j * L / (n : ℕ) ≤ (t : ℝ) + L / (n : ℕ) / 2
  rw [le_div_iff₀ hn, div_le_iff₀ hn]
  have hhalf : L / (n : ℕ) / 2 * (n : ℕ) = L / 2 := by field_simp
  rw [sub_mul, add_mul, hhalf]
  constructor <;> linarith only [hu', hl']

private theorem current_grid_cut_tendsto (t : Set.Ioi (0 : ℝ)) :
    Tendsto (scaledCut t) atTop (𝓝 (t : ℝ)) := by
  have he := current_grid_mesh_tendsto.div_const 2
  rw [zero_div] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun n => (current_grid_rounding_bounds n t).1)
    (fun n => (current_grid_rounding_bounds n t).2)
  · simpa only [sub_zero] using tendsto_const_nhds.sub he
  · simpa only [add_zero] using tendsto_const_nhds.add he

private theorem current_grid_ratio_bound (ζ : ProbeExponent) (t : Set.Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop,
      (currentCutLayers n t : ℝ) / respLayers ζ (nearestPowerBase n) ≤
        C * ((n : ℕ) : ℝ) ^ (-(ζ : ℝ)) := by
  let e : ℝ := 1 + (ζ : ℝ)
  have he : 0 < e := add_pos zero_lt_one ζ.2.1
  refine ⟨((t : ℝ) + 1) * (2 : ℝ) ^ e, mul_pos (add_pos t.2 zero_lt_one)
    (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  filter_upwards [current_grid_power_lower,
    (current_grid_cut_tendsto t).eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))]
    with n hp hj
  let L := gridBase n ^ 19
  let N : ℝ := (n : ℕ)
  let j : ℝ := currentCutLayers n t
  let M : ℝ := respLayers ζ (nearestPowerBase n)
  have hN : 0 < N := Nat.cast_pos.mpr n.2
  have hL : 0 < L := pow_pos (gridBase_pos n) _
  have hceil : (gridBase n ^ 20) ^ e / L ≤ M := Nat.le_ceil _
  have hpos : 0 < (N / 2) ^ e := Real.rpow_pos_of_pos (by positivity) _
  have hden : (N / 2) ^ e ≤ M * L :=
    (Real.rpow_le_rpow (by positivity) hp he.le).trans ((div_le_iff₀ hL).mp hceil)
  have hM : 0 < M := pos_of_mul_pos_left (hpos.trans_le hden) hL.le
  change scaledCut t n < (t : ℝ) + 1 at hj
  change j / M ≤ _
  calc
    j / M = (j * L) / (M * L) := by rw [mul_div_mul_right _ _ hL.ne']
    _ ≤ (j * L) / (N / 2) ^ e :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hL.le) hpos hden
    _ ≤ (((t : ℝ) + 1) * N) / (N / 2) ^ e :=
      div_le_div_of_nonneg_right ((div_lt_iff₀ hN).mp hj).le hpos.le
    _ = ((t : ℝ) + 1) * (2 : ℝ) ^ e * N ^ (-(ζ : ℝ)) := by
      rw [Real.div_rpow hN.le (by norm_num), show N ^ e = N * N ^ (ζ : ℝ) by
        rw [Real.rpow_add hN, Real.rpow_one], Real.rpow_neg hN.le]
      have hζ := Real.rpow_pos_of_pos hN (ζ : ℝ)
      have htwo : 0 < (2 : ℝ) ^ e := Real.rpow_pos_of_pos (by norm_num) _
      field_simp [hN.ne', hζ.ne', htwo.ne']

/-- The rounded current cut converges to the target time, with both sampled lengths
admissible throughout the averaging interval of ls:990. -/
theorem km4_current_grid (ζ : ProbeExponent) (t : Set.Ioi (0 : ℝ)) :
    (∀ᶠ n : ℕ+ in atTop,
      let k := nearestPowerBase n
      let j := currentCutLayers n t
      let M := respLayers ζ k
      0 < j ∧ j < M ∧ ∀ m ∈ Finset.Ico M (2 * M - j),
        admissibleLayers ζ k m ∧ admissibleLayers ζ k (m + j)) ∧
    Tendsto (fun n : ℕ+ =>
      (currentCutLayers n t : ℝ) * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ 19 / (n : ℕ))
      atTop (𝓝 (t : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop,
      (currentCutLayers n t : ℝ) / respLayers ζ (nearestPowerBase n) ≤
        C * ((n : ℕ) : ℝ) ^ (-(ζ : ℝ)) := by
  have hcut := current_grid_cut_tendsto t
  obtain ⟨C, hC, hbound⟩ := current_grid_ratio_bound ζ t
  refine ⟨?_, hcut, C, hC, hbound⟩
  have hdecay : Tendsto (fun n : ℕ+ => C * ((n : ℕ) : ℝ) ^ (-(ζ : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop ζ.2.1).comp current_grid_index_atTop).const_mul C
  filter_upwards [hcut.eventually (eventually_gt_nhds t.2), hbound,
    hdecay.eventually (Iio_mem_nhds zero_lt_one)] with n hcut_pos hj hsmall
  let k := nearestPowerBase n
  let j := currentCutLayers n t
  let M := respLayers ζ k
  have hj_pos : 0 < j := by
    by_contra! hj_zero
    change 0 < (j : ℝ) * gridBase n ^ 19 / (n : ℕ) at hcut_pos
    rw [Nat.eq_zero_of_le_zero hj_zero, Nat.cast_zero, zero_mul, zero_div] at hcut_pos
    exact (lt_irrefl 0) hcut_pos
  have hM : 0 < M := by
    apply Nat.ceil_pos.mpr
    exact div_pos (Real.rpow_pos_of_pos (pow_pos (gridBase_pos n) _) _)
      (pow_pos (gridBase_pos n) _)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hj_lt : j < M := by
    change C * ((n : ℕ) : ℝ) ^ (-(ζ : ℝ)) < 1 at hsmall
    have h := (div_lt_iff₀ hM').mp (hj.trans_lt hsmall)
    rw [one_mul] at h
    exact_mod_cast h
  change 0 < j ∧ j < M ∧ ∀ m ∈ Finset.Ico M (2 * M - j),
    admissibleLayers ζ k m ∧ admissibleLayers ζ k (m + j)
  refine ⟨hj_pos, hj_lt, ?_⟩
  intro m hm
  obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm
  change (M ≤ m ∧ m < 2 * M) ∧ (M ≤ m + j ∧ m + j < 2 * M)
  omega

end FPPFluctuations.Landscape.Lattice
