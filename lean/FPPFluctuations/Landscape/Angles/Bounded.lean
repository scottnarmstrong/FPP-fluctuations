module

public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
public import FPPFluctuations.Frozen.Landscape.Defs.ShearField
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import FPPFluctuations.Landscape.Angles.Small
import FPPFluctuations.Landscape.Angles.ChartChange
import FPPFluctuations.Landscape.Angles.PairLimit
import FPPFluctuations.Landscape.Angles.Readout
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import FPPFluctuations.Landscape.Main.Lattice.Tight.CompactOpen
import FPPFluctuations.Landscape.Main.Lattice.Tube.Approximation
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Two slope charts at a bounded scaled angle: the second field is asymptotically the shear of
the first (landscape.tex, Corollary 10.3, first case). -/

public section

namespace FPPFluctuations.Landscape.Angles

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

/-- The shear is continuous on the space of fields. -/
theorem continuous_shearField (c : ℝ) : Continuous (shearField c) :=
  (ContinuousMap.continuous_precomp _).add continuous_const

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (P : Measure (Config 1)) [IsProbabilityMeasure P]
  (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
  (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
  (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
  (θ θ' : ℕ+ → Slope)

include hU hP hg

/-- At a fixed point the second field is close in probability to the shear of the first. -/
theorem angles_shear_readout {c₀ : ℝ} (z : R4up) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' n : ℝ) - θ n) /
      (U (θ n)).transverse) atTop (𝓝 c₀) →
    AnglesSmall P (fun n w => latticeField n g (θ' n) (U (θ' n)) w z -
      shearField c₀ (latticeField n g (θ n) (U (θ n)) w) z) := by
  intro U hc
  obtain ⟨l, _, hl, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨hheight, hcoord, hsupport⟩ := angles_chart_limits P g ζ σ hσ hg₂ θ θ' hc
  let o := OrderIso.pnatIsoNat
  have hround (x s : ℝ) : Tendsto (fun n => latticeCoordinates n (θ' n) (U (θ' n))
      (roundedLatticeVertex n (θ' n) (U (θ' n)) x s)) atTop (𝓝 (x, s)) := by
    have hn : Tendsto (fun j : ℕ => (((o.symm j : ℕ+) : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).comp o.symm.tendsto_atTop
    have h := (km4_rounded_shift_tendsto (θ := fun j => θ' (o.symm j))
      (U := fun j => U (θ' (o.symm j))) hn hl (fun j => (hbounds (θ' (o.symm j))).1)
      x s).comp o.tendsto_atTop
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, OrderIso.symm_apply_apply]
    rfl
  let u n := roundedLatticeVertex n (θ' n) (U (θ' n)) z.1.1 z.1.2.1
  let v n := roundedLatticeVertex n (θ' n) (U (θ' n)) z.1.2.2.1 z.1.2.2.2
  have hu : Tendsto (fun n => latticeCoordinates n (θ' n) (U (θ' n)) (u n)) atTop _ :=
    hround z.1.1 z.1.2.1
  have hv : Tendsto (fun n => latticeCoordinates n (θ' n) (U (θ' n)) (v n)) atTop _ :=
    hround z.1.2.2.1 z.1.2.2.2
  let q : R4up := ⟨(z.1.1 + c₀ * z.1.2.1, z.1.2.1, z.1.2.2.1 + c₀ * z.1.2.2.2, z.1.2.2.2), z.2⟩
  have hsecond := angles_reward_readout F P g ζ σ hσ hg₂ hU hP hg θ' (z := z) hu hv
  have hfirst := angles_reward_readout F P g ζ σ hσ hg₂ hU hP hg θ (z := q)
    (hcoord u _ _ hu) (hcoord v _ _ hv)
  have hbounded := (angles_eval_bounded
    (fun n => km4_compose_measurable_field n g (θ n) (U (θ n)))
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ) q).sub_small hfirst.neg
  have hratio := hbounded.mul_small (a := fun n => (U (θ n)).height / (U (θ' n)).height - 1)
    (by simpa only [sub_self] using hheight.sub_const 1)
  have hdet := anglesSmall_const (P := P) (a := fun n : ℕ+ =>
    (tangentCost g (θ' n) (v n - u n) - tangentCost g (θ n) (v n - u n)) /
      ((U (θ' n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) -
      (2 * c₀ * (z.1.2.2.1 - z.1.1) + c₀ ^ 2 * (z.1.2.2.2 - z.1.2.1)))
    (by
      have h := (hsupport u v _ _ _ _ hu hv).sub_const
        (2 * c₀ * (z.1.2.2.1 - z.1.1) + c₀ ^ 2 * (z.1.2.2.2 - z.1.2.1))
      rwa [sub_self] at h)
  refine (((hfirst.add hratio).add hdet).sub hsecond).congr' (Eventually.of_forall fun n => ?_)
  funext w
  have hshear : shearField c₀ (latticeField n g (θ n) (U (θ n)) w) z =
      latticeField n g (θ n) (U (θ n)) w q +
        (2 * c₀ * (z.1.2.2.1 - z.1.1) + c₀ ^ 2 * (z.1.2.2.2 - z.1.2.1)) := rfl
  rw [hshear, angles_reward_change n g (θ n) (θ' n) (U (θ n)) (U (θ' n))]
  ring

/-- If the scaled angle converges, the pair of fields converges to the limiting field and its
shear. -/
theorem angles_pair_bounded (μ : FieldLaw) {c₀ : ℝ} :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n => latticeLaw P n g (θ n) (U (θ n))) atTop (𝓝 μ) →
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' n : ℝ) - θ n) /
      (U (θ n)).transverse) atTop (𝓝 c₀) →
    Tendsto (fun n : ℕ+ => ProbabilityMeasure.map
      (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
      (fun w => (latticeField n g (θ n) (U (θ n)) w, latticeField n g (θ' n) (U (θ' n)) w)))
      atTop (𝓝 (μ.map (fun K => (K, shearField c₀ K)))) := by
  intro U hμ hc
  let X n := latticeField n g (θ n) (U (θ n))
  let Y n := latticeField n g (θ' n) (U (θ' n))
  have hX n : Measurable (X n) := km4_compose_measurable_field _ _ _ _
  have hY n : Measurable (Y n) := km4_compose_measurable_field _ _ _ _
  refine angles_pair_tendsto (angles_pair_tight hX hY
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ)
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ')) fun η k hk hη => ?_
  have hk' : Tendsto k atTop atTop := km4_tube_subseq_atTop hk
  have hΦ : Measurable (fun K : Field => (K, shearField c₀ K)) :=
    measurable_id.prodMk (continuous_shearField c₀).measurable
  have hfst : η.map Prod.fst = μ := by
    refine tendsto_nhds_unique ?_ (hμ.comp hk')
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη
      continuous_fst).congr fun n => ?_
    exact ProbabilityMeasure.toMeasure_injective
      (Measure.map_map measurable_fst ((hX (k n)).prodMk (hY (k n))))
  have hpoint (z : R4up) : ∀ᵐ K ∂(η : Measure (Field × Field)), K.2 z = shearField c₀ K.1 z := by
    let f (K : Field × Field) : ℝ := |K.2 z - shearField c₀ K.1 z|
    have hf : Continuous f := (((continuous_eval_const z).comp continuous_snd).sub
      ((continuous_eval_const z).comp ((continuous_shearField c₀).comp continuous_fst))).abs
    have hzero (ε : ℝ) (hε : 0 < ε) : (η : Measure (Field × Field)) {K | ε < f K} = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
      have hopen : IsOpen {K | ε < f K} := isOpen_lt continuous_const hf
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hη hopen).trans ?_
      rw [zero_add]
      refine le_of_le_of_eq (b := liminf (fun _ : ℕ+ => (δ : ℝ≥0∞)) atTop)
        (liminf_le_liminf ?_) (liminf_const _)
      have hmin : 0 < min ε (δ : ℝ) := lt_min hε (by exact_mod_cast hδ)
      filter_upwards [hk'.eventually (angles_shear_readout F P g ζ σ hσ hg₂ hU hP hg θ θ' z hc
        _ hmin)] with n hn
      change (P.map (fun w => (X (k n) w, Y (k n) w))) {K | ε < f K} ≤ _
      rw [Measure.map_apply ((hX (k n)).prodMk (hY (k n))) hopen.measurableSet]
      refine (measure_mono fun w hw => (min_le_left ε (δ : ℝ)).trans_lt hw).trans (hn.trans ?_)
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ENNReal.ofReal_coe_nnreal
    have hall : ∀ᵐ K ∂(η : Measure (Field × Field)), ∀ m : ℕ, ¬ 1 / ((m : ℝ) + 1) < f K :=
      ae_all_iff.mpr fun m => measure_eq_zero_iff_ae_notMem.mp (hzero _ (by positivity))
    filter_upwards [hall] with K hK
    by_contra hne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
    exact hK m hm
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense R4up
  let : Countable D := hD.to_subtype
  have hfield : ∀ᵐ K ∂(η : Measure (Field × Field)), (K.1, shearField c₀ K.1) = K := by
    filter_upwards [ae_all_iff.mpr fun z : D => hpoint z] with K hK
    refine Prod.ext rfl (DFunLike.coe_injective ?_)
    exact (map_continuous _).ext_on hDd (map_continuous _) fun z hz => (hK ⟨z, hz⟩).symm
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hfst]
  change (η : Measure (Field × Field)) =
    ((η : Measure (Field × Field)).map Prod.fst).map (fun K : Field => (K, shearField c₀ K))
  rw [Measure.map_map hΦ measurable_fst]
  exact Measure.map_id.symm.trans
    (Measure.map_congr (hfield.mono fun K (hK : (K.1, shearField c₀ K.1) = K) => hK.symm))

end FPPFluctuations.Landscape.Angles

end
