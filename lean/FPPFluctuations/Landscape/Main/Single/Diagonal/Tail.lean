module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionLocal
import FPPFluctuations.Landscape.Main.Single.Diagonal.Coupling
import FPPFluctuations.Landscape.Main.Single.Diagonal.Separated
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exponential decay of a simultaneous low-diagonal event (ls:291). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem measurableSet_single_diagonal_low (t : ℝ) (ht : 0 < t)
    (x u b : ℝ) (hu : 0 ≤ u) :
    MeasurableSet {K : Field | ∀ z ∈ Icc x (x + u), fieldAt K 0 t ht z z < b} := by
  let p (z : ℝ) : R4up := ⟨(z, 0, z, t), ht⟩
  have hp : Continuous p := by
    exact (continuous_id.prodMk (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).subtype_mk _
  apply IsOpen.measurableSet
  refine isOpen_iff_forall_mem_open.mpr fun K hK => ?_
  have hnonempty : (Icc x (x + u)).Nonempty :=
    ⟨x, le_rfl, le_add_of_nonneg_right hu⟩
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn hnonempty
    (K.continuous.comp hp).continuousOn
  have hzlt : K (p z) < b := hK z hz
  obtain ⟨a, hza, hab⟩ := exists_between hzlt
  refine ⟨{L : Field | MapsTo L (p '' Icc x (x + u)) (Iio a)}, ?_,
    ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc.image hp) isOpen_Iio, ?_⟩
  · intro L hL y hy
    exact (hL (mem_image_of_mem p hy) : L (p y) < a).trans hab
  · rintro _ ⟨y, hy, rfl⟩
    exact (hmax hy).trans_lt hza

/-- A fixed low level has exponentially small probability of persisting across an interval. -/
theorem measure_single_diagonal_low (μ : FieldLaw) (hgeom : criterion_geometry μ)
    (hlocal : criterion_local μ) (t : ℝ) (ht : 0 < t) :
    ∃ v₀ c C : ℝ, 0 < v₀ ∧ 0 < c ∧ 0 < C ∧ ∀ x u : ℝ, 1 ≤ u →
      (μ : Measure Field) {K | ∀ z ∈ Icc x (x + u), fieldAt K 0 t ht z z < -v₀}
        ≤ ENNReal.ofReal (C * Real.exp (-c * u)) := by
  obtain ⟨C₀, hC₀, Cp, _hCp, hcouple⟩ := hlocal
  let ρ := max 1 (8 * Cp 1)
  have hρ : 1 ≤ ρ := le_max_left _ _
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hδ : Cp 1 * ρ ^ (-(1 : ℝ)) ≤ 1 / 8 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    apply (div_le_iff₀ hρpos).mpr
    have h := le_max_right (1 : ℝ) (8 * Cp 1)
    change 8 * Cp 1 ≤ ρ at h
    linarith only [h]
  obtain ⟨B, hB, hpoint⟩ := single_diagonal_point_tail μ hgeom t ht
  let R := C₀ * (ρ * t ^ ((2 : ℝ) / 3))
  have hR : 0 < R := mul_pos hC₀ (mul_pos hρpos (Real.rpow_pos_of_pos ht _))
  let d := 2 * R + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B + 2, Real.log 2 / d, 1, by linarith only [hB], div_pos hlog hd, one_pos,
    fun x u hu => ?_⟩
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  obtain ⟨k, g, hk, hg, hgap⟩ := exists_single_diagonal_grid x u d hu₀ hd
  have hsep (i j : Fin k) (hij : i ≠ j) : 2 * R < |g i - g j| :=
    (lt_add_of_pos_right (2 * R) one_pos).trans_le (hgap i j hij)
  let E : Set Field := {K | ∀ z ∈ Icc x (x + u), fieldAt K 0 t ht z z < -(B + 2)}
  have hE : MeasurableSet E := measurableSet_single_diagonal_low t ht x u (-(B + 2)) hu₀
  change (μ : Measure Field) E ≤ _
  have hjoint : (μ : Measure Field) E ≤ ENNReal.ofReal (1 / 2) ^ k := by
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη _
    let ε := min (η : ℝ) (1 / 8)
    have hε : 0 < ε := lt_min (by exact_mod_cast hη) (by norm_num)
    have hεsmall : ε ≤ 1 / 8 := min_le_right _ _
    obtain ⟨N, z, Q, F, hmap, hi, hF, hupper, hlower⟩ :=
      hcouple t ht ρ hρ k g g (fun j => by
        rw [sub_self, abs_zero]
        exact (mul_pos hρpos (Real.rpow_pos_of_pos ht _)).le) ε hε
    refine (measure_single_diagonal_coupling μ t ht B R _ ε hεsmall hδ hpoint
      g z hsep Q F hmap hi (fun j => (hF j).1) hupper (fun a => hlower a 1 one_pos)
      E hE (fun K hK j => hK (g j) (hg j))).trans ?_
    exact add_le_add_right ((ENNReal.ofReal_le_ofReal (min_le_left (η : ℝ) (1 / 8))).trans
      (by rw [ENNReal.ofReal_coe_nnreal])) _
  refine hjoint.trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num), one_mul]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [← he, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    (k : ℝ) * -Real.log 2 ≤ (u / d) * -Real.log 2 :=
      mul_le_mul_of_nonpos_right hk (neg_nonpos.mpr hlog.le)
    _ = -(Real.log 2 / d) * u := by ring

end FPPFluctuations.Landscape.Single

end
