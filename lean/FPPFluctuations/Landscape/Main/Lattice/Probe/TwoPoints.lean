module

public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeDomain
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Landscape.Main.Lattice.Flattail.Interpolation
import FPPFluctuations.Lattice.CorChart.PassageTime
import FPPFluctuations.Lattice.IntCells.Geometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-! Common-domain expectations and stationarity for two attained profile values
(landscape.tex lines 843–849). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (measurable_walkCost)
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- An ambient real representative of a nodal profile on its attained locus. -/
@[expose] noncomputable def km4ProbeNode (N : ℕ+) (q : ℝ) (i : ℤ) (w : Config 1) : ℝ :=
  (⨅ j : ℤ, tiltedStripCost N q i j w).toReal

private theorem probe_measurable_tiltedStripCost (N : ℕ+) (q : ℝ) (i j : ℤ) :
    Measurable (tiltedStripCost N q i j) := by
  unfold tiltedStripCost
  simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact (measurable_corTimeIn _ _ _).coe_ereal_ennreal.add_const _

theorem km4_probe_measurable_node (N : ℕ+) (q : ℝ) (i : ℤ) :
    Measurable (km4ProbeNode N q i) :=
  (Measurable.iInf (probe_measurable_tiltedStripCost N q i)).ereal_toReal

private theorem probe_measurable_attainment (N : ℕ+) (q : ℝ) (i : ℤ) :
    MeasurableSet {w : Config 1 | has_tilted_strip_minimum N q i w} := by
  classical
  have heq :
      {w : Config 1 | has_tilted_strip_minimum N q i w} =
        ⋃ j : ℤ, ⋃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (N : ℕ) j),
          ⋃ _ : corWalkIn (corStripEdges 0 0 (N : ℕ)) γ,
            {w | (walkCost w γ : ℝ≥0∞) = stripCost 0 (N : ℕ) w i j} ∩
              ⋂ l : ℤ, {w | tiltedStripCost N q i j w ≤ tiltedStripCost N q i l w} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, has_tilted_strip_minimum]
    constructor
    · rintro ⟨j, γ, a, hγ, hw, ha, hmin⟩
      exact ⟨j, γ, hγ, hw, fun l => ha.symm ▸ hmin l⟩
    · rintro ⟨j, γ, hγ, hw, hmin⟩
      refine ⟨j, γ, (walkCost w γ : ℝ) - q * ((j : ℝ) - i), hγ, hw, ?_, ?_⟩
      · simp only [tiltedStripCost, ← hw, EReal.coe_nnreal_eq_coe_real, EReal.coe_sub]
      · intro l
        convert hmin l using 1
        simp only [tiltedStripCost, ← hw, EReal.coe_nnreal_eq_coe_real, EReal.coe_sub]
  rw [heq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun γ =>
    MeasurableSet.iUnion fun _ =>
      (measurableSet_eq_fun (measurable_walkCost γ).coe_nnreal_ennreal
        (measurable_corTimeIn _ _ _)).inter
        (MeasurableSet.iInter fun l => measurableSet_le
          (probe_measurable_tiltedStripCost N q i j) (probe_measurable_tiltedStripCost N q i l))

theorem km4_probe_measurable_pair (N : ℕ+) (q : ℝ) (j : ℤ) :
    MeasurableSet (stripPairLocus N q j) :=
  (probe_measurable_attainment N q 0).inter (probe_measurable_attainment N q j)

theorem km4_probe_flat_node (N : ℕ+) (q : ℝ) (w : flatProfileLocus N q) (i : ℤ) :
    flatProfilePath N q w i = km4ProbeNode N q i w.1 := by
  change linInterp (fun j => tiltedStripProfile N q j ⟨w.1, w.2 j⟩) i = _
  rw [linInterp_intCast]
  rfl

private theorem probe_integrable_of_stretched_tail {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX : Measurable X)
    {c C β r : ℝ} (hc : 0 < c) (hβ : 0 < β) (hr : 0 < r)
    (htail : ∀ z : ℝ, 1 ≤ z → Q {w | z * r < |X w|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) : Integrable X Q := by
  let L := max C (Real.exp c)
  let Y (w : Ω) := |X w| / r
  have hY : Measurable Y := (continuous_abs.measurable.comp hX).div_const _
  have hY₀ : 0 ≤ᵐ[Q] Y := ae_of_all _ fun w => div_nonneg (abs_nonneg _) hr.le
  let G (z : ℝ) := L * Real.exp (-(c * z ^ β))
  have hG : IntegrableOn G (Ioi 0) := by
    have hg := (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 0) (by norm_num) hβ hc).const_mul L
    simpa only [IntegrableOn, G, Real.rpow_zero, one_mul, neg_mul] using hg
  have hG₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] G :=
    ae_of_all _ fun z => mul_nonneg (le_trans (Real.exp_nonneg _) (le_max_right _ _))
      (Real.exp_nonneg _)
  have hbound (z : ℝ) (hz : 0 < z) : Q {w | z < Y w} ≤ ENNReal.ofReal (G z) := by
    by_cases h : 1 ≤ z
    · have hset : {w | z < Y w} = {w | z * r < |X w|} := by
        ext w
        exact lt_div_iff₀ hr
      rw [hset]
      exact (htail z h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hzβ : z ^ β ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hz.le (le_of_not_ge h) hβ.le
      calc
        1 ≤ Real.exp (c + -(c * z ^ β)) := Real.one_le_exp_iff.mpr (by
          linarith only [mul_le_mul_of_nonneg_left hzβ hc.le])
        _ = Real.exp c * Real.exp (-(c * z ^ β)) := Real.exp_add _ _
        _ ≤ G z := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hfin : (∫⁻ w, ENNReal.ofReal (Y w) ∂Q) ≠ ∞ := by
    rw [lintegral_eq_lintegral_meas_lt Q hY₀ hY.aemeasurable]
    apply ne_top_of_le_ne_top
      ((lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hG₀).mpr hG)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hbound z hz
  have hYi := (lintegral_ofReal_ne_top_iff_integrable hY.aestronglyMeasurable hY₀).mp hfin
  apply (integrable_norm_iff hX.aestronglyMeasurable).mp
  refine (hYi.const_mul r).congr (ae_of_all _ fun w => ?_)
  change r * (|X w| / r) = ‖X w‖
  rw [Real.norm_eq_abs, mul_comm, div_mul_cancel₀ _ hr.ne']

/-- Each nodal profile has a first moment, including at the enclosing slopes. -/
theorem km4_probe_integrable_node
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (v : ℝ) (hv : |v| ≤ 5 / 4) (N : ℕ+) (i : ℤ) :
    Integrable (km4ProbeNode N (deriv (slopeCost g.1) v) i) P := by
  obtain ⟨c, C, β, hc, _, hβ, htail⟩ := km4_flat_profile_tails F P hU hP g hg
  let q := deriv (slopeCost g.1) v
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  obtain ⟨hS, hfull, hf, _⟩ := km4_flat_profile_domain F P hU hP g hg v hv N
  have hmap : Q.map Subtype.val = P := by
    rw [show Q = P.comap Subtype.val from rfl, map_comap_subtype_coe hS,
      Measure.restrict_eq_self_of_ae_mem hfull]
  have : IsProbabilityMeasure Q := ⟨by
    rw [← show Q.map Subtype.val Set.univ = Q Set.univ from
      (Measure.map_apply measurable_subtype_coe MeasurableSet.univ).trans
        (congrArg Q preimage_univ), hmap, measure_univ]⟩
  let d : ℝ := (N : ℕ) * dualSlopeCost g.1 q
  have hm := (ContinuousMap.measurable_eval (i : ℝ)).comp hf
  have hcent : Integrable (fun w : flatProfileLocus N q => flatProfilePath N q w i - d) Q :=
    probe_integrable_of_stretched_tail Q (hm.sub_const d) hc hβ
      (Real.rpow_pos_of_pos (by exact_mod_cast N.pos) _)
      (fun z hz => (htail v hv N z hz).1 i)
  have hnode : Integrable (fun w : flatProfileLocus N q => flatProfilePath N q w i) Q := by
    refine (hcent.add (integrable_const d)).congr (ae_of_all _ fun w => ?_)
    exact sub_add_cancel _ _
  rw [← hmap]
  exact (integrable_map_measure (km4_probe_measurable_node N q i).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).2 (by simpa only [Function.comp_def, km4_probe_flat_node] using hnode)

/-- Transfer the absolute increment to the ambient law through the full pair locus. -/
theorem km4_probe_pair_integral (P : Measure (Config 1)) (N : ℕ+) (q : ℝ) (j : ℤ)
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q) :
    (∫ w : stripPairLocus N q j, stripProfileIncrement w ∂P.comap Subtype.val) =
      ∫ w, |km4ProbeNode N q j w - km4ProbeNode N q 0 w| ∂P := by
  have hp := hfull.mono fun w hw => show w ∈ stripPairLocus N q j from ⟨hw 0, hw j⟩
  rw [show (@stripProfileIncrement N q j) =
    (fun w : stripPairLocus N q j => |km4ProbeNode N q j w.1 - km4ProbeNode N q 0 w.1|) from rfl,
    integral_subtype_comap (km4_probe_measurable_pair N q j)
      (fun w => |km4ProbeNode N q j w - km4ProbeNode N q 0 w|),
    Measure.restrict_eq_self_of_ae_mem hp]

/-- At the two sites the real absolute increment is integrable on the frozen locus. -/
theorem km4_probe_pair_domain (P : Measure (Config 1)) (N : ℕ+) (q : ℝ) (j : ℤ)
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q)
    (hi : Integrable (km4ProbeNode N q j) P) (h0 : Integrable (km4ProbeNode N q 0) P) :
    SigmaProbeDomain P N q j := by
  have hp := hfull.mono fun w hw => show w ∈ stripPairLocus N q j from ⟨hw 0, hw j⟩
  have hm := km4_probe_measurable_pair N q j
  refine ⟨hm, hp, ?_⟩
  change Integrable ((fun w => |km4ProbeNode N q j w - km4ProbeNode N q 0 w|) ∘ Subtype.val) _
  exact (integrableOn_iff_comap_subtypeVal hm).mp (hi.sub h0).abs.integrableOn

/-- For an integrable centered increment, its expected minimum with zero is
minus half its absolute first moment. -/
theorem km4_probe_integral_min {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X Q) (hmean : ∫ w, X w ∂Q = 0) :
    (∫ w, min 0 (X w) ∂Q) = -(∫ w, |X w| ∂Q) / 2 := by
  have heq (x : ℝ) : min 0 x = (x - |x|) / 2 := by
    rcases le_total x 0 with hx | hx
    · rw [min_eq_right hx, abs_of_nonpos hx]
      ring
    · rw [min_eq_left hx, abs_of_nonneg hx, sub_self, zero_div]
  simp_rw [heq]
  rw [integral_div, integral_sub hX hX.abs, hmean, zero_sub]

/-- Stationarity centers the signed increment on the common finite domain. -/
theorem km4_probe_flat_centered
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (N : ℕ+) (q : ℝ) (j : ℤ) (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q)
    (hi : Integrable (km4ProbeNode N q j) P) (h0 : Integrable (km4ProbeNode N q 0) P) :
    let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
    let X := fun w : flatProfileLocus N q => flatProfilePath N q w j - flatProfilePath N q w 0
    Integrable X Q ∧ (∫ w, X w ∂Q) = 0 := by
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  have hS := km4_measurableSet_flatProfileLocus N q
  have hfi (i : ℤ) (h : Integrable (km4ProbeNode N q i) P) :
      Integrable (fun w : flatProfileLocus N q => flatProfilePath N q w i) Q := by
    simp_rw [km4_probe_flat_node]
    exact (integrableOn_iff_comap_subtypeVal hS).mp h.integrableOn
  have hs := (km4_flatProfilePath_stationary F P hP N q hfull j).comp
    (measurable_pi_apply (0 : ℤ))
  have heq : (∫ w : flatProfileLocus N q, flatProfilePath N q w j ∂Q) =
      ∫ w : flatProfileLocus N q, flatProfilePath N q w 0 ∂Q := by
    simpa only [Function.comp_apply, zero_add, Int.cast_zero] using hs.integral_eq
  have hf0 : Integrable (fun w : flatProfileLocus N q => flatProfilePath N q w 0) Q := by
    simpa only [Int.cast_zero] using hfi 0 h0
  refine ⟨(hfi j hi).sub hf0, ?_⟩
  change (∫ w : flatProfileLocus N q, flatProfilePath N q w j - flatProfilePath N q w 0 ∂Q) = 0
  rw [integral_sub (hfi j hi) hf0, heq, sub_self]

end FPPFluctuations.Landscape.Lattice
