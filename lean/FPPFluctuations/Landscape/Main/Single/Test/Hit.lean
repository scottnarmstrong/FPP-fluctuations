module

public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-! Hypograph hitting and the weighted integral formula (ls:255–258). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem continuous_outwardPath_joint (lam mu : ℝ) :
    Continuous (fun p : C(ℝ, ℝ) × ℝ => outwardPath p.1 lam mu p.2) := by
  unfold outwardPath
  exact (continuous_eval.add
    (continuous_const.mul (continuous_snd.neg.max continuous_const))).add
      (continuous_const.mul (continuous_snd.max continuous_const))

private theorem measurableSet_outward_hit (lam mu : ℝ) {h : Barrier}
    (hh : UpperSemicontinuous h) :
    MeasurableSet {p : ℝ × C(ℝ, ℝ) | ∃ x : ℝ, (p.1 + outwardPath p.2 lam mu x : ℝ) ≤ h x} := by
  let window (n : ℕ) := Icc (-(n : ℝ)) (n : ℝ)
  let hits (n : ℕ) := {p : ℝ × C(ℝ, ℝ) |
    ∃ x : window n, (p.1 + outwardPath p.2 lam mu x : ℝ) ≤ h x}
  have closed (n : ℕ) : IsClosed (hits n) := by
    let : CompactSpace (window n) := isCompact_iff_compactSpace.mp isCompact_Icc
    let height (q : (ℝ × C(ℝ, ℝ)) × window n) : ℝ :=
      q.1.1 + outwardPath q.1.2 lam mu q.2
    have hc : Continuous height := continuous_fst.fst.add
      ((continuous_outwardPath_joint lam mu).comp
        (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd)))
    have hhyp : IsClosed {q : (ℝ × C(ℝ, ℝ)) × window n | (height q : EReal) ≤ h q.2} :=
      hh.IsClosed_hypograph.preimage
        ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_coe_real_ereal.comp hc))
    have himage : Prod.fst '' {q : (ℝ × C(ℝ, ℝ)) × window n |
        (height q : EReal) ≤ h q.2} = hits n := by
      ext p
      constructor
      · rintro ⟨⟨_, x⟩, hx, rfl⟩
        exact ⟨x, hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨(p, x), hx, rfl⟩
    rw [← himage]
    exact isClosedMap_fst_of_compactSpace _ hhyp
  have hexhaust : {p : ℝ × C(ℝ, ℝ) |
      ∃ x : ℝ, (p.1 + outwardPath p.2 lam mu x : ℝ) ≤ h x} = ⋃ n, hits n := by
    ext p
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨n, ⟨⟨x, abs_le.mp hn.le⟩, hx⟩⟩
    · intro hp
      obtain ⟨_, x, hx⟩ := mem_iUnion.mp hp
      exact ⟨x, hx⟩
  rw [hexhaust]
  exact MeasurableSet.iUnion fun n => (closed n).measurableSet

private theorem outward_hit_sandwich (v : ℝ → ℝ) (h : Barrier) (z : ℝ) :
    ((z : EReal) < ⨆ x, h x - (v x : EReal)) →
      ∃ x : ℝ, (z + v x : ℝ) ≤ h x := by
  rw [lt_iSup_iff]
  rintro ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [EReal.coe_add]
  exact EReal.add_le_of_le_sub hx.le

private theorem outward_hit_le_iSup (v : ℝ → ℝ) (h : Barrier) {z : ℝ}
    (hz : ∃ x : ℝ, (z + v x : ℝ) ≤ h x) :
    (z : EReal) ≤ ⨆ x, h x - (v x : EReal) := by
  obtain ⟨x, hx⟩ := hz
  rw [EReal.coe_add] at hx
  exact ((EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).mpr hx).trans (le_iSup (fun x => h x - (v x : EReal)) x)

private theorem lintegral_outward_weight_Iic {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫⁻ z in Iic c, ENNReal.ofReal (Real.exp (a * z)) =
      (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (Real.exp (a * c)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha c)
    (ae_of_all _ fun z => (Real.exp_pos (a * z)).le), integral_exp_mul_Iic ha,
    ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv, mul_comm]

private theorem lintegral_outward_weight_univ {a : ℝ} (ha : 0 < a) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * z)) = ∞ := by
  let I := ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * z))
  change I = ∞
  by_contra hI
  let r := I.toReal + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let c := Real.log (a * r) / a
  have hdiv : a * c = Real.log (a * r) := by
    dsimp [c]
    field_simp
  have hbound : ENNReal.ofReal r ≤ I := calc
    ENNReal.ofReal r = ∫⁻ z in Iic c, ENNReal.ofReal (Real.exp (a * z)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha c)
        (ae_of_all _ fun z => (Real.exp_pos (a * z)).le), integral_exp_mul_Iic ha, hdiv,
        Real.exp_log (mul_pos ha hr), mul_comm a r, mul_div_cancel_right₀ _ ha.ne']
    _ ≤ I := lintegral_mono' Measure.restrict_le_self le_rfl
  have hle := ENNReal.toReal_mono hI hbound
  rw [ENNReal.toReal_ofReal hr.le] at hle
  exact (lt_add_one I.toReal).not_ge hle

private theorem lintegral_outward_hit_section {a : ℝ} (ha : 0 < a)
    (v : ℝ → ℝ) (h : Barrier) :
    ∫⁻ z, ({z : ℝ | ∃ x : ℝ, (z + v x : ℝ) ≤ h x}).indicator
        (fun z => ENNReal.ofReal (Real.exp (a * z))) z =
      (ENNReal.ofReal a)⁻¹ * EReal.exp ((a : EReal) * (⨆ x, h x - (v x : EReal))) := by
  let m := ⨆ x, h x - (v x : EReal)
  let S := {z : ℝ | ∃ x : ℝ, (z + v x : ℝ) ≤ h x}
  let weight := fun z : ℝ => ENNReal.ofReal (Real.exp (a * z))
  change (∫⁻ z, S.indicator weight z) = (ENNReal.ofReal a)⁻¹ * EReal.exp ((a : EReal) * m)
  have hlo (z : ℝ) (hz : (z : EReal) < m) : z ∈ S := outward_hit_sandwich v h z hz
  have hhi (z : ℝ) (hz : z ∈ S) : (z : EReal) ≤ m := outward_hit_le_iSup v h hz
  by_cases hb : m = ⊥
  · have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      (EReal.coe_ne_bot z) (le_bot_iff.mp (hb ▸ hhi z hz))
    simp [hS, hb, EReal.coe_mul_bot_of_pos ha]
  by_cases ht : m = ⊤
  · have hS : S = univ := eq_univ_of_forall fun z => hlo z (ht.symm ▸ EReal.coe_lt_top z)
    rw [hS, indicator_univ, lintegral_outward_weight_univ ha, ht, EReal.coe_mul_top_of_pos ha,
      EReal.exp_top, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  let c := m.toReal
  have hc : m = (c : EReal) := (EReal.coe_toReal ht hb).symm
  have hLo : Iio c ⊆ S := fun z hz => hlo z (hc ▸ EReal.coe_lt_coe_iff.mpr hz)
  have hHi : S ⊆ Iic c := fun z hz => EReal.coe_le_coe_iff.mp (hc.symm ▸ hhi z hz)
  have hIic : (∫⁻ z, (Iic c).indicator weight z) =
      (ENNReal.ofReal a)⁻¹ * EReal.exp ((a : EReal) * m) := by
    rw [lintegral_indicator measurableSet_Iic, hc, ← EReal.coe_mul, EReal.exp_coe]
    exact lintegral_outward_weight_Iic ha c
  have hIio : (∫⁻ z, (Iio c).indicator weight z) =
      ∫⁻ z, (Iic c).indicator weight z := by
    rw [lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Iic,
      restrict_Iio_eq_restrict_Iic]
  rw [← hIic]
  refine le_antisymm (lintegral_mono (indicator_le_indicator_of_subset hHi fun _ => zero_le)) ?_
  rw [← hIio]
  exact lintegral_mono (indicator_le_indicator_of_subset hLo fun _ => zero_le)

theorem singleTest_eq_weighted_hit (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) (h : Barrier) (hh : parabolic_barrier h) :
    singleTest W lam mu h =
      ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (((lam : ℝ) + mu) * z)) *
        (W : Measure C(ℝ, ℝ)) {B | ∃ x : ℝ, (z + outwardPath B lam mu x : ℝ) ≤ h x} := by
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let S := {p : ℝ × C(ℝ, ℝ) | ∃ x : ℝ,
    (p.1 + outwardPath p.2 lam mu x : ℝ) ≤ h x}
  let weight := fun z : ℝ => ENNReal.ofReal (Real.exp (a * z))
  have hS : MeasurableSet S := measurableSet_outward_hit lam mu hh.1
  have hw : Measurable weight := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  let f := S.indicator (fun p => weight p.1)
  have hf : Measurable f := (hw.comp measurable_fst).indicator hS
  have hs (z : ℝ) : ∫⁻ B, f (z, B) ∂(W : Measure C(ℝ, ℝ)) =
      weight z * (W : Measure C(ℝ, ℝ)) {B | ∃ x : ℝ,
        (z + outwardPath B lam mu x : ℝ) ≤ h x} := by
    let T := {B : C(ℝ, ℝ) | ∃ x : ℝ, (z + outwardPath B lam mu x : ℝ) ≤ h x}
    have hT : MeasurableSet T := hS.preimage (measurable_const.prodMk measurable_id)
    exact lintegral_indicator_const hT (weight z)
  symm
  change (∫⁻ z, weight z * (W : Measure C(ℝ, ℝ)) {B | ∃ x : ℝ,
    (z + outwardPath B lam mu x : ℝ) ≤ h x}) = singleTest W lam mu h
  simp_rw [← hs]
  rw [lintegral_lintegral_swap (f := fun z B => f (z, B)) hf.aemeasurable]
  have hv (B : C(ℝ, ℝ)) : (∫⁻ z, f (z, B)) =
      (ENNReal.ofReal a)⁻¹ * EReal.exp ((a : EReal) *
        (⨆ x, h x - (outwardPath B lam mu x : EReal))) :=
    lintegral_outward_hit_section ha (outwardPath B lam mu) h
  simp_rw [hv]
  exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne')

end FPPFluctuations.Landscape.Single
