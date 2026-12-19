module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import Mathlib.Data.PNat.Basic
import FPPFluctuations.Landscape.Angles.Support
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Units.Equations
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.PNat.Order

/-! The reward of one lattice pair read in two slope charts (landscape.tex, proof of
Corollary 10.3, bounded case). -/

public section

namespace FPPFluctuations.Landscape.Angles

open MeasureTheory Filter Set CurvatureVariance FPPLattice
open FPPFluctuations.Landscape.Lattice
open scoped Topology

/-- The exact change of chart for a transverse coordinate. -/
theorem angles_coordinate_change (n : ℕ+) (θ θ' : Slope) (U U' : LatticeUnits) (u : Vertex 1) :
    (latticeCoordinates n θ U u).1 =
      U'.transverse / U.transverse * (latticeCoordinates n θ' U' u).1 +
        ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' : ℝ) - θ) / U.transverse *
          (latticeCoordinates n θ' U' u).2 := by
  have hN : 0 < ((n : ℕ) : ℝ) := by positivity
  have hq : 0 < ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN _
  have h₃ := km4_cover_third_pow hN.le
  have h₂ := km4_cover_third_sq hN.le
  have ha := U.transverse_pos
  have ha' := U'.transverse_pos
  simp only [latticeCoordinates]
  rw [← h₂]
  generalize ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = q at *
  rw [← h₃]
  field_simp
  ring

/-- The exact change of chart for a reward. -/
theorem angles_reward_change (n : ℕ+) (g : SmoothSlopeCost) (θ θ' : Slope) (U U' : LatticeUnits)
    (w : Config 1) (u v : Vertex 1) :
    latticeReward n g θ' U' w u v =
      U.height / U'.height * latticeReward n g θ U w u v +
        (tangentCost g θ' (v - u) - tangentCost g θ (v - u)) /
          (U'.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hq : 0 < ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have hb := U.height_pos
  have hb' := U'.height_pos
  simp only [latticeReward]
  field_simp
  ring

private theorem angles_support_identity {a a' b b' q k k₁ k₂ dt dx c e G : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hb' : 0 < b') (hq : 0 < q) (hk : 0 < k) (hn : k * a ^ 2 / (2 * b) = 1)
    (hc : c = q * e / a) (hG : G = q ^ 3 * dt * (k₁ * e ^ 2 / 2) + a' * q ^ 2 * dx * (k₂ * e)) :
    G / (b' * q) = k₁ / k * (b / b') * (c ^ 2 * dt) +
      k₂ / k * (a' / a) * (b / b') * (2 * c * dx) := by
  have hb₂ : k * a ^ 2 = 2 * b := by
    rw [div_eq_one_iff_eq (by positivity)] at hn
    exact hn
  have hbe : b = k * a ^ 2 / 2 := by linarith only [hb₂]
  subst hG hc hbe
  field_simp

/-- If the scaled angle converges, the two charts differ by a shear in the limit, the height
units become equal, and the change of support converges to the last terms of `eq:shear`. -/
theorem angles_chart_limits
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ θ' : ℕ+ → Slope) {c₀ : ℝ} :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' n : ℝ) - θ n) /
      (U (θ n)).transverse) atTop (𝓝 c₀) →
    Tendsto (fun n => (U (θ n)).height / (U (θ' n)).height) atTop (𝓝 1) ∧
    (∀ (u : ℕ+ → Vertex 1) (x s : ℝ),
      Tendsto (fun n => latticeCoordinates n (θ' n) (U (θ' n)) (u n)) atTop (𝓝 (x, s)) →
      Tendsto (fun n => latticeCoordinates n (θ n) (U (θ n)) (u n)) atTop (𝓝 (x + c₀ * s, s))) ∧
    ∀ (u v : ℕ+ → Vertex 1) (x s y t : ℝ),
      Tendsto (fun n => latticeCoordinates n (θ' n) (U (θ' n)) (u n)) atTop (𝓝 (x, s)) →
      Tendsto (fun n => latticeCoordinates n (θ' n) (U (θ' n)) (v n)) atTop (𝓝 (y, t)) →
      Tendsto (fun n : ℕ+ => (tangentCost g (θ' n) (v n - u n) -
        tangentCost g (θ n) (v n - u n)) /
          ((U (θ' n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) atTop
        (𝓝 (2 * c₀ * (y - x) + c₀ ^ 2 * (t - s))) := by
  intro U hc
  let : CompactSpace Slope := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨ha, hb, hnorm⟩ := km4_units P g ζ σ hσ hg₂
  obtain ⟨l, C, hl, hC, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  have hk : Continuous (slopeCurvature g) :=
    (g.2.continuous_iteratedDeriv' 2).comp continuous_subtype_val
  have hN : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  have hq (n : ℕ+) : 0 < ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  -- The two slopes approach each other.
  have hd : Tendsto (fun n => dist (θ' n) (θ n)) atTop (𝓝 0) := by
    have hz := (hc.abs.mul_const C).mul (tendsto_inv_atTop_zero.comp hN)
    rw [mul_zero] at hz
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
    have hp := (U (θ n)).transverse_pos
    rw [Subtype.dist_eq, Real.dist_eq, Function.comp_apply, abs_div, abs_mul, abs_of_pos (hq n),
      abs_of_pos hp, ← div_eq_mul_inv, le_div_iff₀ (hq n), div_mul_eq_mul_div, le_div_iff₀ hp,
      mul_comm |_| (_ ^ _)]
    exact mul_le_mul_of_nonneg_left (hbounds (θ n)).2.1 (by positivity)
  have hd' : Tendsto (fun n => dist (θ n) (θ' n)) atTop (𝓝 0) := by simpa only [dist_comm] using hd
  have hheight := angles_ratio_tendsto hb (fun θ => (U θ).height_pos) hd'
  have htrans := angles_ratio_tendsto ha (fun θ => (U θ).transverse_pos) hd
  refine ⟨hheight, ?_, ?_⟩
  · intro u x s hu
    rw [nhds_prod_eq] at hu
    have h := (htrans.mul hu.fst).add (hc.mul hu.snd)
    rw [one_mul] at h
    rw [nhds_prod_eq]
    exact (h.congr fun n => (angles_coordinate_change n (θ n) (θ' n) _ _ (u n)).symm).prodMk
      hu.snd
  · intro u v x s y t hu hv
    rw [nhds_prod_eq] at hu hv
    choose ξ η hξ hη h₁ h₂ using fun n => angles_slope_taylor g (θ n) (θ' n)
    have hr₁ := angles_ratio_tendsto hk hg₂ (squeeze_zero (fun _ => dist_nonneg) hξ hd)
    have hr₂ := angles_ratio_tendsto hk hg₂ (squeeze_zero (fun _ => dist_nonneg) hη hd)
    have hlim := ((hr₁.mul hheight).mul ((hc.pow 2).mul (hv.snd.sub hu.snd))).add
      (((hr₂.mul htrans).mul hheight).mul ((hc.const_mul 2).mul (hv.fst.sub hu.fst)))
    simp only [one_mul] at hlim
    rw [add_comm (c₀ ^ 2 * _)] at hlim
    refine hlim.congr fun n => ?_
    have hN₀ : 0 < ((n : ℕ) : ℝ) := by positivity
    refine (angles_support_identity (U (θ n)).transverse_pos (U (θ n)).height_pos
      (U (θ' n)).height_pos (hq n) (hg₂ (θ n)) (hnorm (θ n)).1 rfl ?_).symm
    have e₁ : slopeCost g.1 (θ' n) = slopeCost g.1 (θ n) +
        slopeTilt g (θ n) * ((θ' n : ℝ) - θ n) +
        slopeCurvature g (ξ n) * ((θ' n : ℝ) - θ n) ^ 2 / 2 := by linarith only [h₁ n]
    have e₂ : slopeTilt g (θ' n) = slopeTilt g (θ n) +
        slopeCurvature g (η n) * ((θ' n : ℝ) - θ n) := by linarith only [h₂ n]
    have hD := mul_pos (U (θ' n)).transverse_pos (Real.rpow_pos_of_pos hN₀ ((2 : ℝ) / 3))
    simp only [tangentCost, latticeCoordinates, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub, e₁, e₂]
    rw [km4_cover_third_sq hN₀.le, km4_cover_third_pow hN₀.le]
    generalize ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = r at *
    have ha' := (U (θ' n)).transverse_pos
    have hr : 0 < r := pos_of_mul_pos_right hD ha'.le
    field_simp
    ring

end FPPFluctuations.Landscape.Angles

end
