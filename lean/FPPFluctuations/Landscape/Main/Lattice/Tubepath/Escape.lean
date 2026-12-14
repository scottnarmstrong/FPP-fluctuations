module

public import FPPFluctuations.Landscape.Main.Lattice.Tubepath.Reward
import FPPFluctuations.Landscape.Main.Lattice.Cover.Cover
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import FPPFluctuations.Landscape.Main.Lattice.Walk.Rectangles
import CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! A walk leaving a tube splits into two walks controlled by endpoint window estimates. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance FPPLattice SimpleGraph Set MeasureTheory Filter
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

/-- Linear walk reward threshold with transverse displacement (d). -/
noncomputable def km4TubeLine (c C τ K d : ℝ) : ℝ :=
  τ ^ ((1 : ℝ) / 3) * (C * K ^ 2 - c * K * d / τ ^ ((2 : ℝ) / 3))

/-- The violation set for one prescribed endpoint window. -/
def km4TubeBadWindow (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (c C τ K a : ℝ) (side : Bool) : Set (Config 1) :=
  {w | ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
    let xy := latticeCoordinates n θ U
    let z := xy (if side then u else v)
    z.1 ∈ Icc a (a + τ ^ ((2 : ℝ) / 3)) ∧ z.2 ∈ Icc 0 τ ∧
    0 ≤ (xy v).2 - (xy u).2 ∧ (xy v).2 - (xy u).2 ≤ τ ∧
    km4TubeLine c C τ K |(xy u).1 - (xy v).1| < km4TubeWalkReward n g θ U w p}

theorem km4_tube_cover_events (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (P : Measure (Config 1)) (c C τ K a L D : ℝ) (hτ : 0 < τ)
    (hbad : ∀ l s, P (km4TubeBadWindow n g θ U c C τ K l s) ≤ ENNReal.ofReal L) :
    ∃ E : Set (Config 1), P E ≤ ENNReal.ofReal (2 * (⌊D⌋₊ + 1 : ℕ) * L) ∧
      ∀ w ∉ E, ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v) (side : Bool),
        let xy := latticeCoordinates n θ U
        let z := xy (if side then u else v)
        z.1 ∈ Icc a (a + D * τ ^ ((2 : ℝ) / 3)) → z.2 ∈ Icc 0 τ →
        0 ≤ (xy v).2 - (xy u).2 → (xy v).2 - (xy u).2 ≤ τ →
        km4TubeWalkReward n g θ U w p ≤ km4TubeLine c C τ K |(xy u).1 - (xy v).1| := by
  let S := τ ^ ((2 : ℝ) / 3)
  let J := ⌊D⌋₊ + 1
  let B (i : Fin 2 × Fin J) := km4TubeBadWindow n g θ U c C τ K (a + (i.2 : ℕ) * S) (i.1 = 0)
  let E := ⋃ i, B i
  have hS : 0 < S := Real.rpow_pos_of_pos hτ _
  have hJ : D < J := by simpa only [J, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one D
  refine ⟨E, km4_cover_product_measure P B Subset.rfl (fun i => hbad _ _), ?_⟩
  intro w hw u v p side xy z hz ht ht₀ ht₁
  obtain ⟨i, hi, hi'⟩ := km4_walk_interval_cover hS
    (mul_lt_mul_of_pos_right hJ hS) hz.1 hz.2
  by_contra! h
  apply hw
  let j : Fin 2 := if side then 0 else 1
  have hj : decide (j = 0) = side := by cases side <;> decide
  refine mem_iUnion.mpr ⟨(j, i), ?_⟩
  change w ∈ km4TubeBadWindow n g θ U c C τ K (a + (i : ℕ) * S) (decide (j = 0))
  rw [hj]
  exact ⟨u, v, p, ⟨hi, hi'⟩, ht, ht₀, ht₁, h⟩

private theorem km4_tube_reward_append (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) {u z v : Vertex 1}
    (p : (latticeGraph 1).Walk u z) (q : (latticeGraph 1).Walk z v) :
    km4TubeWalkReward n g θ U w (p.append q) =
      km4TubeWalkReward n g θ U w p + km4TubeWalkReward n g θ U w q := by
  have htc : tangentCost g θ (v - u) = tangentCost g θ (z - u) + tangentCost g θ (v - z) := by
    simp only [tangentCost, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [km4TubeWalkReward, htc, walkCost_append, NNReal.coe_add, ← add_div]
  congr 1
  ring

theorem km4_tube_escape (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) (t ρ c C M A x : ℝ) (ht : 0 < t) (hρ : 1 ≤ ρ)
    (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hA : 8 * C + M ≤ c * (A - 1) / 2)
    (u v : Vertex 1) (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk u.1 v.1 p)
    (huv : u.1 ≤ v.1)
    (hu : |(latticeCoordinates n θ U u).1 - x| ≤ t ^ ((2 : ℝ) / 3))
    (hux : (latticeCoordinates n θ U u).2 ∈ Icc 0 (2 * t))
    (hvx : (latticeCoordinates n θ U v).2 ∈ Icc 0 (2 * t))
    (he : ∃ z ∈ p.support, A * (ρ * t ^ ((2 : ℝ) / 3)) <
      |(latticeCoordinates n θ U z).1 - x|)
    (hfrom : ∀ (z : Vertex 1) (q : (latticeGraph 1).Walk u z),
      0 ≤ (latticeCoordinates n θ U z).2 - (latticeCoordinates n θ U u).2 →
      (latticeCoordinates n θ U z).2 - (latticeCoordinates n θ U u).2 ≤ 2 * t →
      km4TubeWalkReward n g θ U w q ≤ km4TubeLine c C (2 * t)
        ((⌈ρ ^ 3⌉₊ : ℝ) ^ ((1 : ℝ) / 3))
        |(latticeCoordinates n θ U u).1 - (latticeCoordinates n θ U z).1|)
    (hto : ∀ (z : Vertex 1) (q : (latticeGraph 1).Walk z v),
      0 ≤ (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U z).2 →
      (latticeCoordinates n θ U v).2 - (latticeCoordinates n θ U z).2 ≤ 2 * t →
      km4TubeWalkReward n g θ U w q ≤ km4TubeLine c C (2 * t)
        ((⌈ρ ^ 3⌉₊ : ℝ) ^ ((1 : ℝ) / 3))
        |(latticeCoordinates n θ U z).1 - (latticeCoordinates n θ U v).1|) :
    km4TubeWalkReward n g θ U w p ≤ -(M * ρ ^ 2 * t ^ ((1 : ℝ) / 3)) := by
  classical
  let xy := latticeCoordinates n θ U
  let S := t ^ ((2 : ℝ) / 3)
  let S' := (2 * t) ^ ((2 : ℝ) / 3)
  let H := t ^ ((1 : ℝ) / 3)
  let H' := (2 * t) ^ ((1 : ℝ) / 3)
  let k := ⌈ρ ^ 3⌉₊
  let K := (k : ℝ) ^ ((1 : ℝ) / 3)
  have hρ₀ := zero_lt_one.trans_le hρ
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  have hS' : 0 < S' := Real.rpow_pos_of_pos (by linarith only [ht]) _
  have hH' : 0 < H' := Real.rpow_pos_of_pos (by linarith only [ht]) _
  have hH : H ≤ H' := Real.rpow_le_rpow ht.le (by linarith only [ht]) (by norm_num)
  have hSS' : S' ≤ 2 * S := by
    change (2 * t) ^ ((2 : ℝ) / 3) ≤ _
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
    apply mul_le_mul_of_nonneg_right _ hS.le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hk : ρ ^ 3 ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) < ρ ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK₀ : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hK₃ : K ^ 3 = k := km4_cover_third_pow (Nat.cast_nonneg _)
  have hρK : ρ ≤ K := by
    apply (pow_le_pow_iff_left₀ hρ₀.le hK₀ (by decide : (3 : ℕ) ≠ 0)).mp
    rwa [hK₃]
  have hKρ : K ≤ 2 * ρ := by
    apply (pow_le_pow_iff_left₀ hK₀ (by positivity : 0 ≤ 2 * ρ) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hK₃]
    nlinarith only [hk', show 1 ≤ ρ ^ 3 from one_le_pow₀ hρ,
      show (2 * ρ) ^ 3 = 8 * ρ ^ 3 by ring]
  obtain ⟨z, hz, hzout⟩ := he
  let d := |(xy u).1 - (xy z).1|
  have hd : (A - 1) * ρ * S ≤ d := by
    have hh := abs_sub_le (xy z).1 (xy u).1 x
    rw [abs_sub_comm (xy z).1 (xy u).1] at hh
    have hsρ : S ≤ ρ * S := le_mul_of_one_le_left hS.le hρ
    dsimp only [d]
    linarith only [hh, hu, hzout, hsρ, show (A - 1) * ρ * S = A * (ρ * S) - ρ * S by ring]
  obtain ⟨hzl, hzr⟩ := km4_tube_support_in_strip huv p hp z hz
  have htime {a b : Vertex 1} (hab : a.1 ≤ b.1) : (xy a).2 ≤ (xy b).2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _)
  have hzl' := htime hzl
  have hzr' := htime hzr
  let p₁ := p.takeUntil z hz
  let p₂ := p.dropUntil z hz
  have h₁ := hfrom z p₁ (sub_nonneg.mpr hzl') (by linarith only [hzr', hux.1, hvx.2])
  have h₂ := hto z p₂ (sub_nonneg.mpr hzr') (by linarith only [hzl', hux.1, hvx.2])
  have hA₁ : 0 ≤ A - 1 := by
    have hpos : 0 < c * (A - 1) := by linarith only [hA, hC, hM]
    exact (pos_of_mul_pos_right hpos hc.le).le
  have hdiff : (A - 1) * ρ / 2 ≤ d / S' := by
    apply (le_div_iff₀ hS').mpr
    calc
      _ ≤ ((A - 1) * ρ / 2) * (2 * S) :=
        mul_le_mul_of_nonneg_left hSS' (by positivity)
      _ = (A - 1) * ρ * S := by ring
      _ ≤ _ := hd
  have hneg : c * (A - 1) / 2 * ρ ^ 2 ≤ c * K * d / S' := calc
    _ = c * ρ * ((A - 1) * ρ / 2) := by ring
    _ ≤ c * K * (d / S') := by gcongr
    _ = _ := by ring
  have hpos : C * K ^ 2 ≤ C * (4 * ρ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ hK₀ hKρ _
      _ = _ := by ring
  have hsecond : 0 ≤ c * K * |(xy z).1 - (xy v).1| / S' := by positivity
  have hsum : (C * K ^ 2 - c * K * d / S') +
      (C * K ^ 2 - c * K * |(xy z).1 - (xy v).1| / S') ≤ -(M * ρ ^ 2) := by
    have hh := mul_le_mul_of_nonneg_right hA (sq_nonneg ρ)
    linarith only [hh, hpos, hneg, hsecond]
  calc
    km4TubeWalkReward n g θ U w p =
        km4TubeWalkReward n g θ U w p₁ + km4TubeWalkReward n g θ U w p₂ := by
      rw [← km4_tube_reward_append, p.take_spec hz]
    _ ≤ H' * ((C * K ^ 2 - c * K * d / S') +
        (C * K ^ 2 - c * K * |(xy z).1 - (xy v).1| / S')) := by
      rw [mul_add]
      exact add_le_add h₁ h₂
    _ ≤ H' * (-(M * ρ ^ 2)) := mul_le_mul_of_nonneg_left hsum hH'.le
    _ ≤ -(M * ρ ^ 2 * H) := by
      rw [mul_neg, mul_comm H']
      exact neg_le_neg (mul_le_mul_of_nonneg_left hH (by positivity))

/-- A stretched exponential times a prescribed power is bounded on ([1,∞)). -/
theorem km4_tube_power_tail (c δ q : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : ℝ, 1 ≤ ρ →
      Real.exp (-(c * ρ ^ δ)) ≤ B * ρ ^ (-q) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / δ) c hc
  obtain ⟨l, hl⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)))
  let L := max 1 l
  let B := max 1 (L ^ max (q / δ) 0)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), fun ρ hρ => ?_⟩
  let v := ρ ^ δ
  have hv : 1 ≤ v := Real.one_le_rpow hρ hδ.le
  have hρ₀ := zero_lt_one.trans_le hρ
  have hEq : v ^ (q / δ) = ρ ^ q := by
    change (ρ ^ δ) ^ (q / δ) = _
    rw [← Real.rpow_mul hρ₀.le, mul_comm δ, div_mul_cancel₀ _ hδ.ne']
  have hb : v ^ (q / δ) * Real.exp (-(c * v)) ≤ B := by
    by_cases h : L ≤ v
    · simpa only [neg_mul] using (hl v ((le_max_right _ _).trans h)).le.trans
        (show (1 : ℝ) ≤ B from le_max_left _ _)
    · have hpow : v ^ (q / δ) ≤ L ^ max (q / δ) 0 :=
        (Real.rpow_le_rpow_of_exponent_le hv (le_max_left _ _)).trans
          (Real.rpow_le_rpow (zero_le_one.trans hv) (le_of_not_ge h) (le_max_right _ _))
      have hExp : Real.exp (-(c * v)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (zero_le_one.trans hv)))
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hv) _) hExp).trans
        (hpow.trans (le_max_right _ _))
  rw [hEq] at hb
  calc
    _ = (ρ ^ q * Real.exp (-(c * v))) * ρ ^ (-q) := by
      rw [mul_right_comm, ← Real.rpow_add hρ₀, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hρ₀.le _)

theorem km4_tube_log_bound {D δ ρ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ) (hρ : 1 ≤ ρ) :
    Real.log (D * ρ) ≤ (Real.log D + 1 / δ) * ρ ^ δ := by
  have hD₀ := zero_lt_one.trans_le hD
  have hρ₀ := zero_lt_one.trans_le hρ
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hρ₀ δ)
  rw [Real.log_rpow hρ₀] at hh
  have hlog : Real.log ρ ≤ (1 / δ) * ρ ^ δ := by
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ hδ).mpr
    linarith only [hh]
  rw [Real.log_mul hD₀.ne' hρ₀.ne', add_mul]
  exact add_le_add (le_mul_of_one_le_right (Real.log_nonneg hD) (Real.one_le_rpow hρ hδ.le)) hlog


theorem km4_tube_cover_endpoints {S S' ρ a x y u v : ℝ} (hS : 0 ≤ S) (hSS' : S ≤ S')
    (hρ : 1 ≤ ρ) (hx : x ∈ Icc a (a + S)) (hxy : |x - y| ≤ ρ * S)
    (hu : |u - x| ≤ S) (hv : |v - y| ≤ S) :
    let a₀ := a - (ρ + 1) * S
    let J := 2 * ρ + 4
    u ∈ Icc a₀ (a₀ + J * S') ∧ v ∈ Icc a₀ (a₀ + J * S') := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  obtain ⟨hl', hr'⟩ := abs_le.mp hv
  obtain ⟨hxy₁, hxy₂⟩ := abs_le.mp hxy
  have hρS : S ≤ ρ * S := le_mul_of_one_le_left hS hρ
  have hh := mul_le_mul_of_nonneg_left hSS' (show 0 ≤ 2 * ρ + 4 by linarith only [hρ])
  exact ⟨⟨by linarith only [hl, hx.1, hρS, hS], by linarith only [hr, hx.2, hh, hρS, hS]⟩,
    ⟨by linarith only [hl', hxy₂, hx.1], by linarith only [hr', hxy₁, hx.2, hh, hS]⟩⟩

theorem km4_tube_cover_power {c C ρ B p : ℝ} {K : ℕ} (hc : 0 < c) (hC : 0 < C)
    (hρ : 1 ≤ ρ) (hK : ρ ^ 3 ≤ (K : ℝ))
    (hB : Real.exp (-(c * ρ ^ 3)) ≤ B * ρ ^ (-(p + 1))) :
    2 * (↑(⌊2 * ρ + 4⌋₊ + 1 : ℕ) : ℝ) * (C * Real.exp (-(c * K))) ≤
      (14 * C * B) * ρ ^ (-p) := by
  have hρ₀ := zero_lt_one.trans_le hρ
  have hJ : (⌊2 * ρ + 4⌋₊ + 1 : ℝ) ≤ 7 * ρ := by
    have hh := Nat.floor_le (show 0 ≤ 2 * ρ + 4 by positivity)
    linarith only [hh, hρ]
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hK hc.le))
  calc
    _ ≤ 2 * (7 * ρ) * (C * Real.exp (-(c * ρ ^ 3))) := by
      push_cast
      gcongr
    _ = 14 * C * ρ * Real.exp (-(c * ρ ^ 3)) := by
      generalize Real.exp (-(c * ρ ^ 3)) = v
      ring
    _ ≤ 14 * C * ρ * (B * ρ ^ (-(p + 1))) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by
      rw [show -(p + 1) = -p - 1 by ring, Real.rpow_sub hρ₀, Real.rpow_one]
      field_simp

end FPPFluctuations.Landscape.Lattice
