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
public import FPPFluctuations.Frozen.Landscape.Roots.LatticeTendstoDovFieldLaw
import FPPFluctuations.Landscape.NearGeodesics.JointLimit
import FPPFluctuations.Landscape.NearGeodesics.LimitMap
import FPPFluctuations.Landscape.NearGeodesics.Measurability
import FPPFluctuations.Landscape.NearGeodesics.Trace

/-! Corollary 10.2 (landscape.tex lines 1105–1132), from Theorem A and from the almost sure
existence and uniqueness of the landscape geodesic between fixed points. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft TopologicalSpace
open NearGeodesics

/-- **cor:path** (landscape.tex lines 1105–1132), given that for every fixed pair of points
almost every sample of the directed landscape has a unique geodesic (`hgeo`). Deterministic
sites `u_n, v_n` whose scaled coordinates tend to `(x,s)`, `(y,t)` with `s < t`; `ε_n → 0`.
Jointly with Theorem A and jointly over finitely many pairs, `G_n` converges in law in Hausdorff
distance to the graph of the geodesic; for any measurable selection of almost surely
near-geodesic walks, the interpolated first-hit traces converge in law uniformly to the
geodesic. -/
theorem lattice_nearGeodesics_tendsto_of_geodesicFacts (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g)
    (Λ : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hΛ : IsDirectedLandscapeLaw Λ)
    (hgeo : ∀ (x s y t : ℝ) (hst : s < t), ∀ᵐ K ∂(dovFieldLaw Λ : Measure Field),
      ∃ π : ℝ → ℝ, IsUniqueGeodesic K x s y t hst π) :
    ∃ hgC₂ : ContDiff ℝ 2 (slopeCost g),
      let chart : SmoothSlopeCost := ⟨g, hgC₂⟩
      ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P chart ζ σ)
        (hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ),
        let units := fun θ : Slope => latticeUnits chart σ θ (hσ.2.1 θ) (hg₂ θ)
        ∀ (θ : ℕ+ → Slope) (k : ℕ) (x s y t : Fin k → ℝ) (hst : ∀ i, s i < t i)
          (u v : Fin k → ℕ+ → Vertex 1) (ε : ℕ+ → ℝ),
          (∀ i, Tendsto (fun n => latticeCoordinates n (θ n) (units (θ n)) (u i n)) atTop
            (𝓝 (x i, s i))) →
          (∀ i, Tendsto (fun n => latticeCoordinates n (θ n) (units (θ n)) (v i n)) atTop
            (𝓝 (y i, t i))) →
          (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
          let Pw : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
          (∃ ν : ProbabilityMeasure (Field × (Fin k → NonemptyCompacts (ℝ × ℝ))),
            ν.map Prod.fst = dovFieldLaw Λ ∧
            (∀ᵐ q ∂(ν : Measure (Field × (Fin k → NonemptyCompacts (ℝ × ℝ)))), ∀ i,
              ∃ π : ℝ → ℝ, IsUniqueGeodesic q.1 (x i) (s i) (y i) (t i) (hst i) π ∧
                ((q.2 i : Set (ℝ × ℝ)) = (fun r => (π r, r)) '' Icc (s i) (t i))) ∧
            Tendsto (fun n => Pw.map (fun w =>
                (latticeField n chart (θ n) (units (θ n)) w,
                  fun i => nearGeodesicSet n (θ n) (units (θ n)) w (u i n) (v i n) (ε n))))
              atTop (𝓝 ν)) ∧
          ∀ sel : ∀ (n : ℕ+) (i : Fin k), Config 1 → (latticeGraph 1).Walk (u i n) (v i n),
            (∀ n i (p : (latticeGraph 1).Walk (u i n) (v i n)),
              MeasurableSet {w | sel n i w = p}) →
            (∀ n i, ∀ᵐ w ∂P, IsNearGeodesic n (units (θ n)) w (ε n) (sel n i w)) →
            ∃ ν : ProbabilityMeasure (Field × ((i : Fin k) → C(Icc (s i) (t i), ℝ))),
              ν.map Prod.fst = dovFieldLaw Λ ∧
              (∀ᵐ q ∂(ν : Measure (Field × ((i : Fin k) → C(Icc (s i) (t i), ℝ)))), ∀ i,
                ∃ π : ℝ → ℝ, IsUniqueGeodesic q.1 (x i) (s i) (y i) (t i) (hst i) π ∧
                  ∀ r : Icc (s i) (t i), q.2 i r = π r) ∧
              Tendsto (fun n => Pw.map (fun w =>
                  (latticeField n chart (θ n) (units (θ n)) w,
                    fun i => walkColumnTrace n (θ n) (units (θ n)) (sel n i w) (s i) (t i))))
                atTop (𝓝 ν) := by
  have hU : UsefulLaw F := UsefulLaw.mk' hexp huse₀ huse
  obtain ⟨hgC₂, ζ, σ, hσ, hg₂, -, -, hθ⟩ :=
    lattice_tendsto_dovFieldLaw F hexp huse₀ huse P hP g hg Λ hΛ
  refine ⟨hgC₂, ζ, σ, hσ, hg₂, ?_⟩
  intro units θ k x s y t hst u v ε hu hv hε₀ hε Pw
  have hgeo' := fun i => hgeo (x i) (s i) (y i) (t i) (hst i)
  constructor
  · obtain ⟨ν, h₁, h₂, h₃⟩ := exists_nearGeodesic_joint_limit F P ⟨g, hgC₂⟩ ζ σ hσ hg₂ hU hP hg
      θ (hθ θ) hst hu hv hε hgeo' (T := fun _ => NonemptyCompacts (ℝ × ℝ))
      (Φ := fun i => pathGraph (hst i).le) (fun i => continuous_pathGraph (hst i).le)
      (Y := fun n w i => nearGeodesicSet n (θ n) (units (θ n)) w (u i n) (v i n) (ε n))
      (fun n i => measurable_nearGeodesicSet n (θ n) (units (θ n)) (u i n) (v i n) (ε n)) (by
        filter_upwards [ae_finite_visits F P hU hP] with w hw n i f π η ρ hf hη hρη hmod huv hp
          hn hus hvt
        obtain ⟨hfin, hex⟩ := hw n (units (θ n)) (u i n) (v i n) (ε n)
        exact dist_nearGeodesicSet_le (hst i) f hf hη hρη hmod huv hfin (hex (hε₀ n)) hp hn hus
          hvt)
    refine ⟨ν, h₁, h₂.mono fun q hq i => ?_, h₃⟩
    obtain ⟨π, f, hπ, hf, hqf⟩ := hq i
    refine ⟨π, hπ, ?_⟩
    rw [hqf, coe_pathGraph, image_eq_range]
    simp only [hf]
  · intro sel hsel hnear
    obtain ⟨ν, h₁, h₂, h₃⟩ := exists_nearGeodesic_joint_limit F P ⟨g, hgC₂⟩ ζ σ hσ hg₂ hU hP hg
      θ (hθ θ) hst hu hv hε hgeo' (T := fun i => C(Icc (s i) (t i), ℝ)) (Φ := fun _ f => f)
      (fun _ => continuous_id)
      (Y := fun n w i => walkColumnTrace n (θ n) (units (θ n)) (sel n i w) (s i) (t i))
      (fun n i => measurable_comp_selection (hsel n i)
        fun p => walkColumnTrace n (θ n) (units (θ n)) p (s i) (t i)) (by
        filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun i => hnear n i]
          with w hw n i f π η ρ hf hη hρη hmod huv hp hn hus hvt
        exact dist_walkColumnTrace_le (hst i) f hf hη hρη hmod huv
          (fun z hz => hp z ⟨_, hw n i, hz⟩) hn hus hvt)
    refine ⟨ν, h₁, h₂.mono fun q hq i => ?_, h₃⟩
    obtain ⟨π, f, hπ, hf, hqf⟩ := hq i
    exact ⟨π, hπ, fun r => by rw [hqf]; exact hf r⟩

end FPPFluctuations.Landscape

end
