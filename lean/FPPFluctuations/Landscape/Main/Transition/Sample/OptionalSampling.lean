module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import FPPFluctuations.Landscape.Main.Transition.Sample.DyadicCeilings
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Bounded optional sampling

For the optional sampling step at ls:719–724, apply countable-range sampling at
dyadic ceilings and use the simultaneous path bound to pass to the integral limit.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

public section

namespace FPPFluctuations.Landscape.Transition

private theorem measurable_at_countable_stop {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) {u : Ω → ℝ≥0}
    (hu : IsStoppingTime ℱ fun ω => (u ω : WithTop ℝ≥0))
    (hcount : (range fun ω => (u ω : WithTop ℝ≥0)).Countable) :
    Measurable (fun ω => X (u ω) ω) := by
  let σ : Ω → WithTop ℝ≥0 := fun ω => u ω
  intro s hs
  have hpaste : (fun ω => X (u ω) ω) ⁻¹' s =
      ⋃ i ∈ range σ, {ω | σ ω = i} ∩ (X i.untopA ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hω
      exact ⟨σ ω, mem_range_self ω, rfl, hω⟩
    · rintro ⟨i, _, rfl, hω⟩
      exact hω
  rw [hpaste]
  refine MeasurableSet.biUnion hcount ?_
  rintro _ ⟨ω, rfl⟩
  exact (ℱ.le _ _ (hu.measurableSet_eq_of_countable_range hcount (u ω))).inter
    (hX (u ω) hs)

private theorem integral_at_countable_stop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) {T : ℝ≥0} {u : Ω → ℝ≥0}
    (hu : IsStoppingTime ℱ fun ω => (u ω : WithTop ℝ≥0)) (huT : ∀ ω, u ω ≤ T)
    (hcount : (range fun ω => (u ω : WithTop ℝ≥0)).Countable) :
    (∫ ω, X (u ω) ω ∂P) = ∫ ω, X 0 ω ∂P := by
  let σ : Ω → WithTop ℝ≥0 := fun _ => (0 : ℝ≥0)
  have hσ : IsStoppingTime ℱ σ := isStoppingTime_const ℱ 0
  have hσu : σ ≤ fun ω => (u ω : WithTop ℝ≥0) := fun ω => WithTop.coe_le_coe.mpr zero_le
  have huT' : ∀ ω, (u ω : WithTop ℝ≥0) ≤ T := fun ω => WithTop.coe_le_coe.mpr (huT ω)
  have hσcount : (range σ).Countable := finite_range_const.countable
  have hsamp := hX.stoppedValue_ae_eq_condExp_of_le_of_countable_range hu hσ hσu huT'
    hcount hσcount
  exact ((integral_congr_ae hsamp).trans (integral_condExp hσ.measurableSpace_le)).symm

/-- Bounded optional sampling from finite-valued ceilings of the stopping time. -/
theorem integral_at_bounded_stop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) {T : ℝ≥0} (hT : 0 < T)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ∈ Icc 0 T)
    (hpath : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Ioc 0 T))
    {G : Ω → ℝ} (hG : Integrable G P)
    (hbound : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |X t ω| ≤ G ω) :
    Integrable (fun ω => X (τ ω) ω) P ∧
      (∫ ω, X (τ ω) ω ∂P) = ∫ ω, X 0 ω ∂P := by
  let u (n : ℕ) (ω : Ω) : ℝ≥0 := dyadicCeiling T n (τ ω)
  have hu (n : ℕ) : IsStoppingTime ℱ fun ω => (u n ω : WithTop ℝ≥0) :=
    isStoppingTime_dyadicCeiling hτ hT n
  have huT (n : ℕ) (ω : Ω) : u n ω ≤ T :=
    dyadicCeiling_le_horizon hT (hτT ω).2 n
  have hcount (n : ℕ) : (range fun ω => (u n ω : WithTop ℝ≥0)).Countable :=
    (finite_range_dyadicCeiling hT (fun ω => (hτT ω).2) n).countable
  let F (n : ℕ) (ω : Ω) : ℝ := X (u n ω) ω
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) P :=
    (measurable_at_countable_stop
      (fun t => ((hX.stronglyMeasurable t).mono (ℱ.le t)).measurable)
      (hu n) (hcount n)).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (X (τ ω) ω)) := by
    filter_upwards [hpath] with ω hω
    by_cases hz : τ ω = 0
    · simpa only [F, u, hz, dyadicCeiling_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => X 0 ω) atTop (𝓝 (X 0 ω)))
    · have hpos : 0 < τ ω := pos_of_ne_zero hz
      have ht : τ ω ∈ Ioc 0 T := ⟨hpos, (hτT ω).2⟩
      have hwithin : Tendsto (fun n => u n ω) atTop (𝓝[Ioc 0 T] (τ ω)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_dyadicCeiling hT (τ ω),
          Eventually.of_forall fun n => ⟨hpos.trans_le (le_dyadicCeiling hT n (τ ω)), huT n ω⟩⟩
      exact (hω _ ht).tendsto.comp hwithin
  have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ G ω := by
    filter_upwards [hbound] with ω hω
    simpa only [F, Real.norm_eq_abs] using hω (u n ω) ⟨zero_le, huT n ω⟩
  refine ⟨hG.mono (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) ?_, ?_⟩
  · filter_upwards [hbound] with ω hω
    exact (hω (τ ω) (hτT ω)).trans (le_abs_self (G ω))
  · have hintegral := tendsto_integral_of_dominated_convergence G hmeas hG hdom hlim
    have heq (n : ℕ) : (∫ ω, F n ω ∂P) = ∫ ω, X 0 ω ∂P :=
      integral_at_countable_stop hX (hu n) (huT n) (hcount n)
    simp only [heq] at hintegral
    exact tendsto_nhds_unique hintegral tendsto_const_nhds

end FPPFluctuations.Landscape.Transition
