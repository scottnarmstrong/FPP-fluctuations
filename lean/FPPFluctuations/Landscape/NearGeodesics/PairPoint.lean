module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import FPPFluctuations.Frozen.Landscape.Defs.GridInterp
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.InstMeasurableSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.InstBorelSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.IsNearGeodesic
public import FPPFluctuations.Frozen.Landscape.Defs.NearGeodesicSet
public import FPPFluctuations.Frozen.Landscape.Defs.WalkColumnTrace
public import FPPFluctuations.Frozen.Landscape.Defs.IsUniqueGeodesic
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The reward of a converging pair is bounded below in probability
(landscape.tex lines 1116–1117). -/

public section

open MeasureTheory Filter Set CurvatureVariance
open scoped ENNReal Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice

variable {θ : ℕ+ → Slope} {U : ℕ+ → LatticeUnits} {u v : ℕ+ → Vertex 1} {x s y t : ℝ}

theorem eventually_pairPoint_mem (hst : s < t)
    (hu : Tendsto (fun n => latticeCoordinates n (θ n) (U n) (u n)) atTop (𝓝 (x, s)))
    (hv : Tendsto (fun n => latticeCoordinates n (θ n) (U n) (v n)) atTop (𝓝 (y, t)))
    {C : Set R4up} (hC : C ∈ 𝓝 (⟨(x, s, y, t), hst⟩ : R4up)) :
    ∀ᶠ n in atTop, ∃ h : (u n).1 < (v n).1, latticePairPoint n (θ n) (U n) (u n) (v n) h ∈ C := by
  obtain ⟨O, hO, hOC⟩ := mem_nhds_subtype _ _ _ |>.1 hC
  filter_upwards [hu.snd_nhds.eventually_lt hv.snd_nhds hst,
    (hu.fst_nhds.prodMk_nhds (hu.snd_nhds.prodMk_nhds
      (hv.fst_nhds.prodMk_nhds hv.snd_nhds))).eventually hO] with n h₁ h₂
  have h : (u n).1 < (v n).1 := by
    change ((u n).1 : ℝ) / (n : ℕ) < ((v n).1 : ℝ) / (n : ℕ) at h₁
    rwa [div_lt_div_iff_of_pos_right (by positivity), Int.cast_lt] at h₁
  exact ⟨h, hOC h₂⟩

theorem exists_reward_lower (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) {μ : FieldLaw}
    (hlim : Tendsto (fun n => latticeLaw P n g (θ n) (U n)) atTop (𝓝 μ)) (hst : s < t)
    (hu : Tendsto (fun n => latticeCoordinates n (θ n) (U n) (u n)) atTop (𝓝 (x, s)))
    (hv : Tendsto (fun n => latticeCoordinates n (θ n) (U n) (v n)) atTop (𝓝 (y, t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      P {w | latticeReward n g (θ n) (U n) w (u n) (v n) < -M} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hCz⟩ := exists_compact_mem_nhds (⟨(x, s, y, t), hst⟩ : R4up)
  let O : ℕ → Set Field := fun M => {K | MapsTo K C (Ioi (-(M : ℝ)))}
  have hOo (M) : IsOpen (O M) := ContinuousMap.isOpen_setOfPred_mapsTo hC isOpen_Ioi
  have hOm : Monotone O := fun M M' h K hK z hz =>
    lt_of_le_of_lt (neg_le_neg (Nat.cast_le.2 h)) (hK hz)
  have hOu : ⋃ M, O M = univ := by
    refine eq_univ_of_forall fun K => mem_iUnion.2 ?_
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn K.continuous.continuousOn
    obtain ⟨M, hM⟩ := exists_nat_gt B
    exact ⟨M, fun z hz => by
      have := (abs_le.1 (hB z hz)).1
      change -(M : ℝ) < K z
      linarith only [this, hM]⟩
  have hlimO := tendsto_measure_iUnion_atTop (μ := (μ : Measure Field)) hOm
  rw [hOu, measure_univ] at hlimO
  have hlt : 1 - ENNReal.ofReal ε < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨M, hM⟩ := (hlimO.eventually_const_lt hlt).exists
  refine ⟨M, Nat.cast_nonneg M, ?_⟩
  have hev := eventually_lt_of_lt_liminf
    (hM.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (hOo M)))
  filter_upwards [hev, eventually_pairPoint_mem hst hu hv hCz] with n hn hpt
  obtain ⟨h, hp⟩ := hpt
  rw [km4_compose_measure_latticeLaw P n g _ _ (hOo M).measurableSet] at hn
  refine (measure_mono (t := (latticeField n g (θ n) (U n) ⁻¹' O M)ᶜ) fun w hw hwO => ?_).trans ?_
  · have h₁ : -(M : ℝ) < _ := hwO hp
    rw [km4_field_at_lattice_pair] at h₁
    exact lt_asymm h₁ hw
  · rw [prob_compl_eq_one_sub (km4_compose_measurable_field n g _ _ (hOo M).measurableSet)]
    exact tsub_le_iff_tsub_le.1 hn.le

end FPPFluctuations.Landscape.NearGeodesics

end
