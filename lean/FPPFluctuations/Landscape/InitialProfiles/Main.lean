module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import CurvatureVariance.Statements.Space.PtNorm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import KPZDirectedLandscape.Frozen.Defs.R4up
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceIoiZero
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfileValue
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfile
import FPPFluctuations.Frozen.Landscape.Roots.LatticeTendstoDovFieldLaw
import FPPFluctuations.Landscape.InitialProfiles.Approximation
import FPPFluctuations.Landscape.InitialProfiles.LandscapeEnvelope
import FPPFluctuations.Landscape.InitialProfiles.Limit
import FPPFluctuations.Landscape.InitialProfiles.Localization
import FPPFluctuations.Landscape.InitialProfiles.Measurability
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid

/-! Corollary 10.1 (`cor:profiles`, landscape.tex lines 1088–1103): joint convergence of the
interpolated field and of the lattice profiles of any finite list of initial conditions. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology Uniformity

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft
open FPPFluctuations.Landscape.Lattice

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

/-- An entourage of the product space contains all pairs with the same field and with profiles
uniformly close on one compact set. -/
private theorem exists_profile_entourage {k : ℕ}
    {V : Set ((Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ))) ×
      (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ))))}
    (hV : V ∈ 𝓤 (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)))) :
    ∃ (Q : Set (ℝ × Ioi (0 : ℝ))) (η : ℝ), IsCompact Q ∧ 0 < η ∧
      ∀ (K : Field) (H H' : Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)),
        (∀ i, ∀ p ∈ Q, |H i p - H' i p| < η) → ((K, H), (K, H')) ∈ V := by
  rw [uniformity_prod_eq_comap_prod, mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨W₁, hW₁, W₂, hW₂, hWW⟩ := mem_prod_iff.mp hW
  rw [Pi.uniformity, mem_iInf_of_finite] at hW₂
  obtain ⟨t, ht, rfl⟩ := hW₂
  choose s hs hst using fun i => mem_comap.mp (ht i)
  obtain ⟨Q, B, hQ, hB, hQB⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff _).mp
    (iInter_mem.mpr hs)
  obtain ⟨η, hη, hηB⟩ := Metric.mem_uniformity_dist.mp hB
  refine ⟨Q, η, hQ, hη, fun K H H' h => hWV (hWW ⟨refl_mem_uniformity hW₁, ?_⟩)⟩
  refine mem_iInter.mpr fun i => hst i ?_
  exact mem_iInter.mp (hQB fun p hp => hηB (h i p hp)) i

/-- **Joint convergence of the profiles**, given weak convergence of the fields. The limit
profiles are attained maxima. -/
theorem lattice_profiles_tendsto_of_field
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (θ : ℕ+ → Slope) (μ : FieldLaw)
    (hl : Tendsto (fun n => latticeLaw P n g (θ n)
      (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n)))) atTop (𝓝 μ))
    {k : ℕ} (f : Fin k → C(ℝ, ℝ)) (hf : ∀ i, ∃ C : ℝ, ∀ x, f i x ≤ C * (1 + |x|)) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ ν : ProbabilityMeasure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ))),
      ν.map Prod.fst = μ ∧
      (∀ᵐ p ∂(ν : Measure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)))),
        ∀ (i : Fin k) (y : ℝ) (t : Ioi (0 : ℝ)),
          IsGreatest (range fun x : ℝ => f i x + fieldAt p.1 0 t t.2 x y) (p.2 i (y, t))) ∧
      Tendsto (fun n => ProbabilityMeasure.map
          (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
          (fun w => (latticeField n g (θ n) (U (θ n)) w,
            fun i => latticeProfile n g (θ n) (U (θ n)) (f i) w)))
        atTop (𝓝 ν) := by
  intro U
  obtain ⟨ν, hν₁, hν₂, hν₃⟩ := exists_joint_limit μ
    (ae_hasProfileEnvelope F P g ζ σ hσ hg₂ hU hP hg θ μ hl) f hf
  refine ⟨ν, hν₁, hν₂.mono fun p hp i y t => hp i (y, t), ?_⟩
  have hfield (n : ℕ+) : Measurable (latticeField n g (θ n) (U (θ n))) :=
    km4_compose_measurable_field n g (θ n) (U (θ n))
  refine tendsto_map_of_approximation
    (Y := fun R n w => jointTruncProfile f R (latticeField n g (θ n) (U (θ n)) w))
    (fun n => ((hfield n).prodMk (Measurable.of_eval fun i =>
      measurable_latticeProfile n g (θ n) (U (θ n)) (f i))).aemeasurable)
    (fun R n => ((continuous_jointTruncProfile f R).measurable.comp (hfield n)).aemeasurable)
    (fun R => ?_) hν₃ ?_
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl
      (continuous_jointTruncProfile f R)
    refine h.congr fun n => ?_
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (continuous_jointTruncProfile f R).measurable (hfield n)
  · intro V hV ε hε
    obtain ⟨Q, η, hQ, hη, hclose⟩ := exists_profile_entourage hV
    have hε' : 0 < ε / (k + 1) := by positivity
    have hloc (i : Fin k) : ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ+ in atTop,
        P {w | ¬ ∀ p ∈ Q, |latticeProfile n g (θ n) (U (θ n)) (f i) w p -
          truncProfile (f i) R (latticeField n g (θ n) (U (θ n)) w) p| < η} ≤
            ENNReal.ofReal (ε / (k + 1)) := by
      obtain ⟨R₀, hR₀⟩ := latticeProfile_localization F P g ζ σ hσ hg₂ hU hP hg θ (hf i) hQ hη hε'
      obtain ⟨N, hN⟩ := exists_nat_ge R₀
      filter_upwards [eventually_ge_atTop N] with R hR
      exact hR₀ R (hN.trans (by exact_mod_cast hR))
    filter_upwards [eventually_all.mpr hloc] with R hR
    filter_upwards [eventually_all.mpr hR] with n hn
    refine (measure_mono (t := ⋃ i, {w | ¬ ∀ p ∈ Q,
      |latticeProfile n g (θ n) (U (θ n)) (f i) w p -
        truncProfile (f i) R (latticeField n g (θ n) (U (θ n)) w) p| < η}) ?_).trans ?_
    · intro w hw
      by_contra h
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at h
      refine hw ?_
      rw [jointTruncProfile_eq]
      exact hclose _ _ _ h
    · refine (measure_iUnion_fintype_le _ _).trans
        ((Finset.sum_le_sum fun i _ => hn i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      apply ENNReal.ofReal_le_ofReal
      rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith only [hε, mul_comm ε ((k : ℝ) + 1)]

/-- **cor:profiles** (landscape.tex lines 1088–1103). For continuous `f` with
`f(x) ≤ C(1+|x|)`, jointly with Theorem A, the lattice profiles of any finite list converge
locally uniformly in law on `ℝ × (0, ∞)` to `sup_x {f(x) + 𝓛(x,0;y,t)}`. The limit is the
unique law on `Field × (Fin k → C(ℝ × (0,∞), ℝ))` with first marginal the landscape and
second coordinates almost surely equal to the variational formula (`IsLUB`, so no junk). -/
theorem lattice_profiles_tendsto (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g)
    (Λ : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hΛ : IsDirectedLandscapeLaw Λ) :
    ∃ hgC₂ : ContDiff ℝ 2 (slopeCost g),
      let chart : SmoothSlopeCost := ⟨g, hgC₂⟩
      ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P chart ζ σ)
        (hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ),
        let units := fun θ : Slope => latticeUnits chart σ θ (hσ.2.1 θ) (hg₂ θ)
        ∀ (k : ℕ) (f : Fin k → C(ℝ, ℝ)), (∀ i, ∃ C : ℝ, ∀ x, f i x ≤ C * (1 + |x|)) →
        ∀ θ : ℕ+ → Slope,
          ∃ ν : ProbabilityMeasure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ))),
            ν.map Prod.fst = dovFieldLaw Λ ∧
            (∀ᵐ p ∂(ν : Measure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)))),
              ∀ (i : Fin k) (y : ℝ) (t : Ioi (0 : ℝ)),
                IsLUB (range fun x : ℝ => f i x + fieldAt p.1 0 t t.2 x y) (p.2 i (y, t))) ∧
            Tendsto (fun n => ProbabilityMeasure.map
                (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
                (fun w => (latticeField n chart (θ n) (units (θ n)) w,
                  fun i => latticeProfile n chart (θ n) (units (θ n)) (f i) w)))
              atTop (𝓝 ν) := by
  obtain ⟨hgC₂, ζ, σ, hσ, hg₂, _, _, hθ⟩ :=
    lattice_tendsto_dovFieldLaw F hexp huse₀ huse P hP g hg Λ hΛ
  refine ⟨hgC₂, ζ, σ, hσ, hg₂, fun k f hf θ => ?_⟩
  obtain ⟨ν, h₁, h₂, h₃⟩ := lattice_profiles_tendsto_of_field F P ⟨g, hgC₂⟩ ζ σ hσ hg₂
    (UsefulLaw.mk' hexp huse₀ huse) hP hg θ (dovFieldLaw Λ) (hθ θ) f hf
  exact ⟨ν, h₁, h₂.mono fun p hp i y t => (hp i y t).isLUB, h₃⟩

end FPPFluctuations.Landscape.InitialProfiles

end
