module

public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import FPPFluctuations.Landscape.InitialProfiles.Variational
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The joint limit law of the field and the profiles given by `eq:KPZ` with `s = 0`
(landscape.tex lines 1097–1103). -/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

/-- The field together with its truncated profiles. -/
noncomputable def jointTruncProfile {k : ℕ} (f : Fin k → C(ℝ, ℝ)) (R : ℝ) (K : Field) :
    Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)) :=
  (K, fun i => truncProfile (f i) R K)

theorem jointTruncProfile_eq {k : ℕ} (f : Fin k → C(ℝ, ℝ)) (R : ℝ) (K : Field) :
    jointTruncProfile f R K = (K, fun i => truncProfile (f i) R K) := by
  unfold jointTruncProfile
  rfl

theorem continuous_jointTruncProfile {k : ℕ} (f : Fin k → C(ℝ, ℝ)) (R : ℝ) :
    Continuous (jointTruncProfile f R) := by
  unfold jointTruncProfile
  exact continuous_id.prodMk (continuous_pi fun i => continuous_truncProfile (f i) R)

/-- If almost every field has the parabolic envelope, the laws of the field and its truncated
profiles converge to a law whose second coordinates are the attained variational formulas. -/
theorem exists_joint_limit (μ : FieldLaw) (hμ : ∀ᵐ K ∂(μ : Measure Field), HasProfileEnvelope K)
    {k : ℕ} (f : Fin k → C(ℝ, ℝ)) (hf : ∀ i, ∃ C : ℝ, ∀ x, f i x ≤ C * (1 + |x|)) :
    ∃ ν : ProbabilityMeasure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ))),
      ν.map Prod.fst = μ ∧
      (∀ᵐ p ∂(ν : Measure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)))),
        ∀ i q, IsGreatest (range (profileObjective (f i) p.1 q)) (p.2 i q)) ∧
      Tendsto (fun R : ℕ => μ.map (jointTruncProfile f R)) atTop (𝓝 ν) := by
  classical
  let G (K : Field) : Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)) :=
    (K, fun i => if h : HasProfileEnvelope K then
      (exists_variational_profile (hf i) h).choose else 0)
  have hlim : ∀ᵐ K ∂(μ : Measure Field),
      Tendsto (fun R : ℕ => jointTruncProfile f R K) atTop (𝓝 (G K)) := by
    filter_upwards [hμ] with K hK
    simp_rw [jointTruncProfile_eq]
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    simp only [dite_eq_left hK]
    exact (exists_variational_profile (hf i) hK).choose_spec.2
  have hmeas (R : ℕ) : AEMeasurable (jointTruncProfile f R) (μ : Measure Field) :=
    (continuous_jointTruncProfile f R).measurable.aemeasurable
  have hG : AEMeasurable G (μ : Measure Field) := aemeasurable_of_tendsto_metrizable_ae'
    hmeas hlim
  have hfst : (μ.map G).map Prod.fst = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hG]
    exact Measure.map_id
  refine ⟨μ.map G, hfst, ?_, (tendstoInDistribution_of_ae_tendsto hmeas hG hlim).tendsto⟩
  have henv : ∀ᵐ p ∂(μ.map G : Measure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)))),
      HasProfileEnvelope p.1 := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
    rw [← ProbabilityMeasure.toMeasure_map, hfst]
    exact hμ
  have hconv : ∀ᵐ p ∂(μ.map G : Measure (Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)))),
      Tendsto (fun R : ℕ => jointTruncProfile f R p.1) atTop (𝓝 p) := by
    have hset : MeasurableSet {p : Field × (Fin k → C(ℝ × Ioi (0 : ℝ), ℝ)) |
        Tendsto (fun R : ℕ => jointTruncProfile f R p.1) atTop (𝓝 p)} :=
      measurableSet_tendsto_fun
        (fun R : ℕ => (continuous_jointTruncProfile f R).measurable.comp measurable_fst)
        measurable_id
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hG hset]
    exact hlim
  filter_upwards [henv, hconv] with p hp hpt i q
  obtain ⟨H, hH, hHt⟩ := exists_variational_profile (hf i) hp
  have h₂ := tendsto_pi_nhds.mp ((continuous_snd.tendsto p).comp hpt) i
  have h₃ : Tendsto (fun R : ℕ => truncProfile (f i) R p.1) atTop (𝓝 (p.2 i)) := by
    simpa only [Function.comp_def, jointTruncProfile_eq] using h₂
  rw [tendsto_nhds_unique h₃ hHt]
  exact hH q

end FPPFluctuations.Landscape.InitialProfiles

end
