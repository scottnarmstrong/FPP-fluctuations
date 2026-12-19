module

public import FPPFluctuations.Landscape.NearGeodesics.Walks
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.NearGeodesics.Confinement
import FPPFluctuations.Landscape.NearGeodesics.Envelope
import FPPFluctuations.Landscape.NearGeodesics.LimitMap
import FPPFluctuations.Landscape.NearGeodesics.Stability
import FPPFluctuations.Landscape.NearGeodesics.WeakLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Joint convergence in law of the interpolated field and of observables that are close to a
function of the geodesic as soon as all visits are close to its graph, for finitely many pairs
(landscape.tex lines 1128–1132). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice

/-- A continuous path on `[s, t]` has a common scale for its oscillation. -/
private theorem exists_path_modulus {π : ℝ → ℝ} {s t η : ℝ} (h : ContinuousOn π (Icc s t))
    (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η / 2 ∧
      ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, |r - r'| ≤ 3 * ρ → |π r - π r'| ≤ η / 2 := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous h) (η / 2) (half_pos hη)
  refine ⟨min (η / 2) (δ / 4), lt_min (half_pos hη) (by positivity), min_le_left _ _,
    fun r hr r' hr' hd => ?_⟩
  have := min_le_right (η / 2) (δ / 4)
  have h' := hmod r hr r' hr' (by rw [Real.dist_eq]; linarith only [this, hd, hδ])
  rw [Real.dist_eq] at h'
  exact h'.le

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (P : Measure (Config 1)) [IsProbabilityMeasure P]
  (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
  (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
  (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
  (θ : ℕ+ → Slope) {μ : FieldLaw}
  (hlim : Tendsto (fun n => latticeLaw P n g (θ n)
    (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n)))) atTop (𝓝 μ))
  {k : ℕ} {u v : Fin k → ℕ+ → Vertex 1} {x s y t : Fin k → ℝ} (hst : ∀ i, s i < t i)
  (hu : ∀ i, Tendsto (fun n => latticeCoordinates n (θ n)
    (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) (u i n)) atTop (𝓝 (x i, s i)))
  (hv : ∀ i, Tendsto (fun n => latticeCoordinates n (θ n)
    (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) (v i n)) atTop (𝓝 (y i, t i)))
  {e : ℕ+ → ℝ} (he : Tendsto e atTop (𝓝 0))

include hU hP hg hlim hst hu hv he

/-- One event of small probability, at every scale, outside which all visits for all pairs are
confined. -/
private theorem exists_confinement_event {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    let U := fun n : ℕ+ => latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))
    ∃ E : ℕ+ → Set (Config 1), (∀ n, P (E n) ≤ ε) ∧ ∀ i,
      (∃ R : ℝ, ∀ᶠ n in atTop, ∀ w ∉ E n, ∀ z ∈ nearVisits n (U n) w (u i n) (v i n) (e n),
        (u i n).1 ≤ z.1 → z.1 ≤ (v i n).1 → |(latticeCoordinates n (θ n) (U n) z).1| ≤ R) ∧
      ∀ (side : Bool) (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ w ∉ E n,
        ∀ z ∈ nearVisits n (U n) w (u i n) (v i n) (e n),
          (if side then (latticeCoordinates n (θ n) (U n) z).2 ≤
              (latticeCoordinates n (θ n) (U n) (u i n)).2 + δ
            else (latticeCoordinates n (θ n) (U n) (v i n)).2 - δ ≤
              (latticeCoordinates n (θ n) (U n) z).2) →
          dist (latticeCoordinates n (θ n) (U n) z)
            (latticeCoordinates n (θ n) (U n) (if side then u i n else v i n)) ≤ η := by
  intro U
  let S : Fin k → {a : ℝ // 0 < a} → ℕ+ → Set (Config 1) := fun i R n =>
    {w | ∃ z ∈ nearVisits n (U n) w (u i n) (v i n) (e n),
      (u i n).1 ≤ z.1 ∧ z.1 ≤ (v i n).1 ∧ R.1 < |(latticeCoordinates n (θ n) (U n) z).1|}
  let N : Fin k → ℕ × Bool → {a : ℝ // 0 < a} → ℕ+ → Set (Config 1) := fun i j δ n =>
    {w | ∃ z ∈ nearVisits n (U n) w (u i n) (v i n) (e n),
      (if j.2 then (latticeCoordinates n (θ n) (U n) z).2 ≤
          (latticeCoordinates n (θ n) (U n) (u i n)).2 + δ.1
        else (latticeCoordinates n (θ n) (U n) (v i n)).2 - δ.1 ≤
          (latticeCoordinates n (θ n) (U n) z).2) ∧
      1 / ((j.1 : ℝ) + 1) < dist (latticeCoordinates n (θ n) (U n) z)
        (latticeCoordinates n (θ n) (U n) (if j.2 then u i n else v i n))}
  obtain ⟨a, E, hE, hsub⟩ := exists_common_event P
    (fun (j : Fin k × Option (ℕ × Bool)) => j.2.elim (S j.1) (N j.1)) hε (by
      rintro ⟨i, _ | j⟩ ε' hε'
      · obtain ⟨R, hR⟩ := exists_strip_bound F P g ζ σ hσ hg₂ hU hP hg θ hlim (hst i) (hu i)
          (hv i) he hε'
        refine ⟨⟨max R 1, lt_max_of_lt_right one_pos⟩, hR.mono fun n hn =>
          (measure_mono ?_).trans hn⟩
        rintro w ⟨z, hz, h₁, h₂, h₃⟩
        exact ⟨z, hz, h₁, h₂, (le_max_left _ _).trans_lt h₃⟩
      · obtain ⟨δ, hδ, h⟩ := exists_end_bound F P g ζ σ hσ hg₂ hU hP hg θ hlim (hst i) (hu i)
          (hv i) he j.2 (η := 1 / ((j.1 : ℝ) + 1)) (by positivity) hε'
        exact ⟨⟨δ, hδ⟩, h⟩)
  refine ⟨E, hE, fun i => ⟨⟨(a (i, none)).1, ?_⟩, fun side η hη => ?_⟩⟩
  · filter_upwards [hsub (i, none)] with n hn w hw z hz h₁ h₂
    exact not_lt.1 fun h => hw (hn ⟨z, hz, h₁, h₂, h⟩)
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    refine ⟨(a (i, some (m, side))).1, (a (i, some (m, side))).2, ?_⟩
    filter_upwards [hsub (i, some (m, side))] with n hn w hw z hz h₁
    exact (not_lt.1 fun h => hw (hn ⟨z, hz, h₁, h⟩)).trans hm.le

/-- The joint limit. The observables `Y n w i` are close to `Φ i f` whenever all visits of the
near-geodesic walks are close to the graph of the path `f`. -/
theorem exists_nearGeodesic_joint_limit
    (hgeo : ∀ i, ∀ᵐ K ∂(μ : Measure Field), ∃ π, IsUniqueGeodesic K (x i) (s i) (y i) (t i)
      (hst i) π)
    {T : Fin k → Type} [∀ i, MetricSpace (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
    {Φ : ∀ i, C(Icc (s i) (t i), ℝ) → T i} (hΦ : ∀ i, Continuous (Φ i))
    {Y : ℕ+ → Config 1 → ∀ i, T i} (hYm : ∀ n i, Measurable fun w => Y n w i)
    (hY : ∀ᵐ w ∂P, ∀ (n : ℕ+) (i : Fin k) (f : C(Icc (s i) (t i), ℝ)) (π : ℝ → ℝ) (η ρ : ℝ),
      (∀ r : Icc (s i) (t i), f r = π r) → 0 ≤ η → ρ ≤ η / 2 →
      (∀ r ∈ Icc (s i) (t i), ∀ r' ∈ Icc (s i) (t i), |r - r'| ≤ 3 * ρ → |π r - π r'| ≤ η / 2) →
      (u i n).1 < (v i n).1 →
      (∀ z ∈ nearVisits n (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) w (u i n) (v i n)
        (e n), ∃ r ∈ Icc (s i) (t i), dist (latticeCoordinates n (θ n)
          (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) z) (π r, r) ≤ ρ) →
      1 / ((n : ℕ) : ℝ) ≤ ρ → |((u i n).1 : ℝ) / (n : ℕ) - s i| ≤ ρ →
      |((v i n).1 : ℝ) / (n : ℕ) - t i| ≤ ρ → dist (Y n w i) (Φ i f) ≤ η) :
    ∃ ν : ProbabilityMeasure (Field × ∀ i, T i), ν.map Prod.fst = μ ∧
      (∀ᵐ q ∂(ν : Measure (Field × ∀ i, T i)), ∀ i, ∃ (π : ℝ → ℝ) (f : C(Icc (s i) (t i), ℝ)),
        IsUniqueGeodesic q.1 (x i) (s i) (y i) (t i) (hst i) π ∧ (∀ r, f r = π r) ∧
          q.2 i = Φ i f) ∧
      Tendsto (fun n => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        fun w => (latticeField n g (θ n)
          (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) w, Y n w)) atTop (𝓝 ν) := by
  choose Γ G hΓ hG hGae hgood using fun i => exists_measurable_geodesic (μ : Measure Field)
    (x i) (s i) (y i) (t i) (hst i) (hgeo i)
  let Ψ : Field → ∀ i, T i := fun K i => Φ i (Γ i K)
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun i => (hΦ i).measurable.comp (hΓ i)
  have hpair : Measurable fun K : Field => (K, Ψ K) := measurable_id.prodMk hΨ
  refine ⟨μ.map fun K => (K, Ψ K), ?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    change ((μ : Measure Field).map _).map _ = _
    rw [Measure.map_map measurable_fst hpair]
    exact Measure.map_id
  · have hS₁ : MeasurableSet {q : Field × ∀ i, T i | ∀ i, q.1 ∈ G i} := by
      have h : {q : Field × ∀ i, T i | ∀ i, q.1 ∈ G i} = ⋂ i, Prod.fst ⁻¹' G i := by
        ext q
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      rw [h]
      exact MeasurableSet.iInter fun i => measurable_fst (hG i)
    have hS : MeasurableSet {q : Field × ∀ i, T i | (∀ i, q.1 ∈ G i) ∧ q.2 = Ψ q.1} :=
      hS₁.inter (measurableSet_eq_fun measurable_snd (hΨ.comp measurable_fst))
    have hae : ∀ᵐ q ∂((μ : Measure Field).map fun K => (K, Ψ K)),
        q ∈ {q : Field × ∀ i, T i | (∀ i, q.1 ∈ G i) ∧ q.2 = Ψ q.1} :=
      (ae_map_iff hpair.aemeasurable hS).2
        ((ae_all_iff.2 hGae).mono fun K hK => ⟨hK, rfl⟩)
    change ∀ᵐ q ∂((μ : Measure Field).map fun K => (K, Ψ K)), _
    filter_upwards [hae] with q hq i
    obtain ⟨π, hπ, hval⟩ := hgood i q.1 (hq.1 i)
    exact ⟨π, Γ i q.1, hπ, hval, by rw [hq.2]⟩
  · refine tendsto_map_prod_of_stable (S := Field) (T := ∀ i, T i)
      (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
      (fun n => km4_compose_measurable_field n g _ _)
      (fun n => measurable_pi_iff.2 fun i => hYm n i) hlim hΨ fun ε hε => ?_
    obtain ⟨E, hE, hconf⟩ := exists_confinement_event F P g ζ σ hσ hg₂ hU hP hg θ hlim hst hu hv
      he hε
    obtain ⟨N', hN', hgoodN⟩ := hY.exists_mem
    let N : Set (Config 1) := N'ᶜ
    have hN : P N = 0 := mem_ae_iff.1 hN'
    refine ⟨fun n => E n ∪ N, fun n => ?_, ?_⟩
    · refine (measure_union_le _ _).trans ?_
      change P (E n) + P N ≤ ε
      rw [hN, add_zero]
      exact hE n
    filter_upwards [ae_all_iff.2 hGae] with K hK W hW
    obtain ⟨η, hη, hηW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
    have hone (i : Fin k) : ∃ V ∈ 𝓝 K, ∀ᶠ n in atTop, ∀ w ∉ E n ∪ N,
        latticeField n g (θ n) (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))) w ∈ V →
          dist (Y n w i) (Ψ K i) ≤ η := by
      obtain ⟨π, hπ, hval⟩ := hgood i K (hK i)
      obtain ⟨ρ, hρ, hρη, hmod⟩ := exists_path_modulus hπ.1 hη
      obtain ⟨⟨R, hR⟩, hends⟩ := hconf i
      obtain ⟨V, hV, hev⟩ := visits_near_graph g (hst i) (hu i) (hv i) he hR
        (fun η hη => by simpa only [ite_true] using hends true η hη)
        (fun η hη => by simpa only [Bool.false_eq_true, ite_false] using hends false η hη) hπ hρ
      refine ⟨V, hV, ?_⟩
      filter_upwards [hev, (hu i).snd_nhds.eventually_lt (hv i).snd_nhds (hst i),
        (tendsto_const_nhds.div_atTop tendsto_pnat_coe_real).eventually_le_const hρ,
        (hu i).snd_nhds.eventually (Metric.closedBall_mem_nhds _ hρ),
        (hv i).snd_nhds.eventually (Metric.closedBall_mem_nhds _ hρ)]
        with n h₁ h₂ h₃ h₄ h₅ w hw hwV
      rw [mem_union, not_or] at hw
      have huv : (u i n).1 < (v i n).1 := by
        change ((u i n).1 : ℝ) / (n : ℕ) < ((v i n).1 : ℝ) / (n : ℕ) at h₂
        rwa [div_lt_div_iff_of_pos_right (by positivity), Int.cast_lt] at h₂
      exact hgoodN w (notMem_compl_iff.1 hw.2) n i (Γ i K) π η ρ hval hη.le hρη hmod huv
        (h₁ w hw.1 hwV) h₃ h₄ h₅
    choose V hV hev using hone
    refine ⟨⋂ i, V i, iInter_mem.2 hV, ?_⟩
    filter_upwards [eventually_all.2 hev] with n hn w hw hwV
    exact hηW ((dist_pi_le_iff hη.le).2 fun i => hn i w hw (mem_iInter.1 hwV i))

end FPPFluctuations.Landscape.NearGeodesics

end
