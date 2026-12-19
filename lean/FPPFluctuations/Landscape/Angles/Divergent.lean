module

public import FPPFluctuations.Landscape.Angles.Restriction
public import FPPFluctuations.Landscape.Angles.TubeEdges
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import FPPFluctuations.Landscape.Angles.Escape
import FPPFluctuations.Landscape.Angles.IndepLimit
import FPPFluctuations.Landscape.Angles.PairLimit
import FPPFluctuations.Landscape.Angles.Readout
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Tight.CompactOpen
import FPPFluctuations.Landscape.Main.Lattice.Tube.Approximation
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds

/-! Two slope charts at a diverging scaled angle: the two limiting fields are independent
(landscape.tex, Corollary 10.3, second case). -/

public section

namespace FPPFluctuations.Landscape.Angles

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem angles_time_away {θ : ℕ+ → Slope} {U : ℕ+ → LatticeUnits} {u v : ℕ+ → Vertex 1}
    {z : R4up} (hz : z ∈ anglesAway)
    (hu : Tendsto (fun n => (latticeCoordinates n (θ n) (U n) (u n)).2) atTop (𝓝 z.1.2.1))
    (hv : Tendsto (fun n => (latticeCoordinates n (θ n) (U n) (v n)).2) atTop (𝓝 z.1.2.2.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ q : Vertex 1, InStrip (u n).1 (v n).1 q →
      δ ≤ |(latticeCoordinates n (θ n) (U n) q).2| := by
  have hmono (n : ℕ+) {p q : Vertex 1} (h : p.1 ≤ q.1) :
      (latticeCoordinates n (θ n) (U n) p).2 ≤ (latticeCoordinates n (θ n) (U n) q).2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  rcases hz with hz | hz
  · refine ⟨z.1.2.1 / 2, half_pos hz, ?_⟩
    filter_upwards [hu.eventually_const_lt (half_lt_self hz)] with n hn q hq
    exact (hn.le.trans (hmono n hq.1)).trans (le_abs_self _)
  · refine ⟨-z.1.2.2.2 / 2, half_pos (neg_pos.mpr hz), ?_⟩
    filter_upwards [hv.eventually_lt_const (show z.1.2.2.2 < z.1.2.2.2 / 2 by
      linarith only [hz])] with n hn q hq
    have := neg_abs_le (latticeCoordinates n (θ n) (U n) q).2
    linarith only [this, hn, hmono n hq.2]

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (P : Measure (Config 1)) [IsProbabilityMeasure P]
  (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
  (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
  (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)

include hU hP hg

/-- A crossing away from time zero is approximated in probability by a function of the weights
of the edges of a tube which stays away from time zero. -/
theorem angles_tube_single (θ : ℕ+ → Slope) {z : R4up} (hz : z ∈ anglesAway) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ Q : ℝ, R ≤ Q → ∀ᶠ n in atTop, ∃ A : Config 1 → ℝ,
      Measurable[anglesEdgeInfo (anglesTubeEdges n (θ n) (U (θ n)) Q Q⁻¹)] A ∧
      P {w | ε < |A w - latticeField n g (θ n) (U (θ n)) w z|} ≤ ENNReal.ofReal ε := by
  intro U ε hε
  obtain ⟨l, _, hl, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨R, hR, htube⟩ := angles_tube_exhaust F P g ζ σ hσ hg₂ hU hP hg θ z (ε / 2) (half_pos hε)
  have hu := angles_rounded_tendsto (θ := θ) (U := fun n => U (θ n)) hl
    (fun n => (hbounds (θ n)).1) z.1.1 z.1.2.1
  have hv := angles_rounded_tendsto (θ := θ) (U := fun n => U (θ n)) hl
    (fun n => (hbounds (θ n)).1) z.1.2.2.1 z.1.2.2.2
  obtain ⟨δ, hδ, htime⟩ := angles_time_away hz hu.snd_nhds hv.snd_nhds
  refine ⟨max (|z.1.1| + R) δ⁻¹, lt_max_of_lt_right (inv_pos.mpr hδ), fun Q hQ => ?_⟩
  have hQδ : Q⁻¹ ≤ δ := inv_le_of_inv_le₀ hδ ((le_max_right _ _).trans hQ)
  filter_upwards [htube, htime, angles_strip_readout F P g ζ σ hσ hg₂ hU hP hg θ hu hv
    (ε / 2) (half_pos hε)] with n h₁ h₂ h₃
  obtain ⟨h, h₁⟩ := h₁
  obtain ⟨_, h₃⟩ := h₃
  refine ⟨_, angles_measurable_tubeReward n g (θ n) (U (θ n)) _ _ z.1.1 R Q⁻¹ Q
    ((le_max_left _ _).trans hQ) fun q hq => hQδ.trans (h₂ q hq), ?_⟩
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h₁ h₃).trans_eq ?_))
  · by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hcon hw
    rw [hcon.1] at hw
    linarith only [hcon.2, hw, hε]
  · rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Along a diverging scaled angle, finite lists of crossings away from time zero in the two
charts are approximated in probability by independent vectors. -/
theorem angles_lists_approx (θ θ' : ℕ+ → Slope) {ι ι' : Type} [Fintype ι] [Fintype ι']
    (z : ι → R4up) (z' : ι' → R4up) (hz : ∀ i, z i ∈ anglesAway) (hz' : ∀ i, z' i ∈ anglesAway) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n : ℕ+ => |((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' n : ℝ) - θ n) /
      (U (θ n)).transverse|) atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ (A : Config 1 → ι → ℝ) (B : Config 1 → ι' → ℝ),
      Measurable A ∧ Measurable B ∧ IndepFun A B P ∧
      (∀ i, P {w | ε < |A w i - latticeField n g (θ n) (U (θ n)) w (z i)|} ≤ ENNReal.ofReal ε) ∧
      ∀ i, P {w | ε < |B w i - latticeField n g (θ' n) (U (θ' n)) w (z' i)|} ≤
        ENNReal.ofReal ε := by
  intro U hc ε hε
  obtain ⟨l, C, hl, hC, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  choose R hR hA using fun i =>
    angles_tube_single F P g ζ σ hσ hg₂ hU hP hg θ (hz i) ε hε
  choose R' hR' hB using fun i =>
    angles_tube_single F P g ζ σ hσ hg₂ hU hP hg θ' (hz' i) ε hε
  obtain ⟨M, hM⟩ := Finite.exists_le R
  obtain ⟨M', hM'⟩ := Finite.exists_le R'
  let Q := max 1 (max M M')
  have hQ : 0 < Q := lt_max_of_lt_left one_pos
  have hMQ : M ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hMQ' : M' ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  have hle (E : Set (Edge 1)) : anglesEdgeInfo E ≤ (inferInstance : MeasurableSpace (Config 1)) :=
    iSup₂_le fun e _ => (measurable_pi_apply e).comap_le
  filter_upwards [eventually_all.mpr fun i => hA i Q ((hM i).trans hMQ),
    eventually_all.mpr fun i => hB i Q ((hM' i).trans hMQ'),
    hc.eventually_gt_atTop ((Q + C / l * Q) * Q)] with n hA hB hn
  choose A hAm hA using hA
  choose B hBm hB using hB
  refine ⟨fun w i => A i w, fun w i => B i w,
    measurable_pi_iff.mpr fun i => (hAm i).mono (hle _) le_rfl,
    measurable_pi_iff.mpr fun i => (hBm i).mono (hle _) le_rfl,
    angles_indep_of_disjoint_edges hP (angles_tubeEdges_disjoint n (θ n) (θ' n) (U (θ n))
      (U (θ' n)) ?_) hAm hBm, hA, hB⟩
  rw [← div_eq_mul_inv, lt_div_iff₀ hQ]
  refine lt_of_le_of_lt ?_ hn
  have hratio : (U (θ' n)).transverse / (U (θ n)).transverse ≤ C / l :=
    div_le_div₀ hC.le (hbounds (θ' n)).2.1 hl (hbounds (θ n)).1
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right hratio hQ.le) _) hQ.le

/-- If the scaled angle diverges, the pair of fields converges to two independent copies of the
limiting field. -/
theorem angles_pair_divergent (θ θ' : ℕ+ → Slope) (μ : FieldLaw)
    (hcomp : ∀ᵐ K ∂(μ : Measure Field), AnglesComposes K) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    Tendsto (fun n => latticeLaw P n g (θ n) (U (θ n))) atTop (𝓝 μ) →
    Tendsto (fun n => latticeLaw P n g (θ' n) (U (θ' n))) atTop (𝓝 μ) →
    Tendsto (fun n : ℕ+ => |((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' n : ℝ) - θ n) /
      (U (θ n)).transverse|) atTop atTop →
    Tendsto (fun n : ℕ+ => ProbabilityMeasure.map
      (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
      (fun w => (latticeField n g (θ n) (U (θ n)) w, latticeField n g (θ' n) (U (θ' n)) w)))
      atTop (𝓝 (μ.prod μ)) := by
  intro U hμ hμ' hc
  let X n := latticeField n g (θ n) (U (θ n))
  let Y n := latticeField n g (θ' n) (U (θ' n))
  have hX n : Measurable (X n) := km4_compose_measurable_field _ _ _ _
  have hY n : Measurable (Y n) := km4_compose_measurable_field _ _ _ _
  refine angles_pair_tendsto (angles_pair_tight hX hY
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ)
    (km4_lattice_tight F P g ζ σ hσ hg₂ hU hP hg θ')) fun η k hk hη => ?_
  have hk' : Tendsto k atTop atTop := km4_tube_subseq_atTop hk
  have hfst : η.map Prod.fst = μ := by
    refine tendsto_nhds_unique ?_ (hμ.comp hk')
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη
      continuous_fst).congr fun n => ?_
    exact ProbabilityMeasure.toMeasure_injective
      (Measure.map_map measurable_fst ((hX (k n)).prodMk (hY (k n))))
  have hsnd : η.map Prod.snd = μ := by
    refine tendsto_nhds_unique ?_ (hμ'.comp hk')
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη
      continuous_snd).congr fun n => ?_
    exact ProbabilityMeasure.toMeasure_injective
      (Measure.map_map measurable_snd ((hX (k n)).prodMk (hY (k n))))
  have hfst' : (η : Measure (Field × Field)).map Prod.fst = μ :=
    congrArg ProbabilityMeasure.toMeasure hfst
  have hsnd' : (η : Measure (Field × Field)).map Prod.snd = μ :=
    congrArg ProbabilityMeasure.toMeasure hsnd
  have hind : IndepFun Prod.fst Prod.snd (η : Measure (Field × Field)) := by
    refine angles_indep_of_away (by rwa [hfst']) (by rwa [hsnd']) fun ι ι' _ _ z z' hz hz' => ?_
    let e (K : Field × Field) : (ι → ℝ) × (ι' → ℝ) := (fun i => K.1 (z i), fun i => K.2 (z' i))
    have he₁ : Continuous fun (K : Field) (i : ι) => K (z i) :=
      continuous_pi fun i => continuous_eval_const (z i)
    have he₂ : Continuous fun (K : Field) (i : ι') => K (z' i) :=
      continuous_pi fun i => continuous_eval_const (z' i)
    have he : Continuous e := (he₁.comp continuous_fst).prodMk (he₂.comp continuous_snd)
    refine angles_indep_limit (P := P) (X := fun n w i => X (k n) w (z i))
      (Y := fun n w i => Y (k n) w (z' i)) (fun n => he₁.measurable.comp (hX (k n)))
      (fun n => he₂.measurable.comp (hY (k n))) (he₁.measurable.comp measurable_fst)
      (he₂.measurable.comp measurable_snd) ?_ fun ε hε => hk'.eventually
        (angles_lists_approx F P g ζ σ hσ hg₂ hU hP hg θ θ' z z' hz hz' hc ε hε)
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη he).congr fun n => ?_
    exact ProbabilityMeasure.toMeasure_injective
      (Measure.map_map he.measurable ((hX (k n)).prodMk (hY (k n))))
  apply ProbabilityMeasure.toMeasure_injective
  have h := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mp hind
  rw [hfst', hsnd'] at h
  exact Measure.map_id.symm.trans h

end FPPFluctuations.Landscape.Angles

end
