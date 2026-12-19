module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import KPZDirectedLandscape.FieldProbability.Means.Convergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Order.Filter.AtTopBot.Map

/-! Weak limits with a deterministic parameter, and convergence of all moments of real laws
with uniformly bounded absolute moments (used for landscape.tex lines 136–146). -/

public section

namespace FPPFluctuations.Landscape.AiryRow

open MeasureTheory Filter Set KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal Topology

/-- A continuous readout with a convergent deterministic parameter preserves weak limits. -/
theorem airyRow_tendsto_map_param {ι X Y Z : Type*} {L : Filter ι}
    [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : ι → ProbabilityMeasure X} {ρ₀ : ProbabilityMeasure X} (hρ : Tendsto ρ L (𝓝 ρ₀))
    {d : ι → Y} {d₀ : Y} (hd : Tendsto d L (𝓝 d₀)) {G : X × Y → Z} (hG : Continuous G) :
    Tendsto (fun n => (ρ n).map (fun x => G (x, d n))) L
      (𝓝 (ρ₀.map (fun x => G (x, d₀)))) := by
  have key (ν : ProbabilityMeasure X) (y : Y) :
      (ν.prod (diracProba y)).map G = ν.map (fun x => G (x, y)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν : Measure X).prod (Measure.dirac y)).map G = (ν : Measure X).map _
    rw [Measure.prod_dirac, Measure.map_map hG.measurable (by fun_prop)]
    rfl
  simp_rw [← key]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ((ProbabilityMeasure.continuous_prod.tendsto (ρ₀, diracProba d₀)).comp
      (hρ.prodMk_nhds ((continuous_diracProba.tendsto d₀).comp hd))) hG

private theorem abs_pow_rpow_two (x : ℝ) (k : ℕ) :
    |x ^ k| ^ (2 : ℝ) = |x| ^ ((2 * k : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, Real.rpow_two, abs_pow, ← pow_mul, mul_comm]

/-- A weakly convergent sequence of real laws with uniformly bounded absolute moments of every
order has convergent moments of every order, and its limit has all moments. -/
theorem airyRow_moments_of_tendsto {ρ : ℕ+ → ProbabilityMeasure ℝ} {ρ₀ : ProbabilityMeasure ℝ}
    (hρ : Tendsto ρ atTop (𝓝 ρ₀))
    (hM : ∀ p : ℝ, 0 < p → ∃ M : ℝ≥0, ∀ n,
      ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂(ρ n : Measure ℝ) ≤ M) (k : ℕ) :
    (∀ n, Integrable (fun x : ℝ => x ^ k) (ρ n : Measure ℝ)) ∧
      Integrable (fun x : ℝ => x ^ k) (ρ₀ : Measure ℝ) ∧
      Tendsto (fun n => ∫ x, x ^ k ∂(ρ n : Measure ℝ)) atTop
        (𝓝 (∫ x, x ^ k ∂(ρ₀ : Measure ℝ))) := by
  let e := OrderIso.pnatIsoNat
  let q : C(ℝ, ℝ) := ⟨fun x => x ^ k, by fun_prop⟩
  have hbound : ∃ M : ℝ≥0, ∀ m : ℕ,
      ∫⁻ x, ENNReal.ofReal (|q x| ^ (2 : ℝ)) ∂((ρ ∘ e.symm) m : Measure ℝ) ≤ M := by
    change ∃ M : ℝ≥0, ∀ m : ℕ,
      ∫⁻ x, ENNReal.ofReal (|x ^ k| ^ (2 : ℝ)) ∂(ρ (e.symm m) : Measure ℝ) ≤ M
    simp_rw [abs_pow_rpow_two]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, fun m => by simp⟩
    · obtain ⟨M, h⟩ := hM ((2 * k : ℕ) : ℝ) (by exact_mod_cast Nat.mul_pos two_pos hk)
      exact ⟨M, fun m => h _⟩
  obtain ⟨M, hbound⟩ := hbound
  obtain ⟨h₁, h₂, h₃⟩ := tendsto_integral_of_tendsto_of_uniformlyIntegrableLaws
    (hρ.comp e.symm.tendsto_atTop) q
    (uniformlyIntegrableLaws_of_moment_bound 2 one_lt_two M hbound)
  refine ⟨fun n => ?_, h₂, ?_⟩
  · have h := h₁ (e n)
    rw [Function.comp_apply, OrderIso.symm_apply_apply] at h
    exact h
  · have h := h₃.comp e.tendsto_atTop
    simp only [Function.comp_def, OrderIso.symm_apply_apply] at h
    exact h

end FPPFluctuations.Landscape.AiryRow

end
