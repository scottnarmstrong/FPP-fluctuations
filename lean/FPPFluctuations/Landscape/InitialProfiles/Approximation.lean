module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The approximation theorem for convergence in law, with the error measured in entourages. It
is applied to the localization error of the truncated suprema (landscape.tex line 1102). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Uniformity

namespace FPPFluctuations.Landscape.InitialProfiles

variable {Ω E : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}

private theorem integral_sub_le_of_close [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {φ : E → ℝ}
    (hφ : Continuous φ) {M η ε : ℝ} (hM : ∀ x y, |φ x - φ y| ≤ M) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    {U : Set (E × E)} (hU : ∀ x y, (x, y) ∈ U → |φ x - φ y| ≤ η)
    (hbad : (P : Measure Ω) {w | (X w, Y w) ∉ U} ≤ ENNReal.ofReal ε) :
    |(∫ e, φ e ∂(P.map X : Measure E)) - ∫ e, φ e ∂(P.map Y : Measure E)| ≤ η + M * ε := by
  obtain ⟨w₀⟩ := P.nonempty
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (X w₀) (X w₀))
  let S := toMeasurable (P : Measure Ω) {w | (X w, Y w) ∉ U}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hSP : (P : Measure Ω).real S ≤ ε := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε hbad
  have hint {Z : Ω → E} (hZ : AEMeasurable Z P) :
      Integrable (fun w => φ (Z w)) (P : Measure Ω) := by
    refine Integrable.of_bound (hφ.measurable.comp_aemeasurable hZ).aestronglyMeasurable
      (|φ (X w₀)| + M) (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    have h₁ := abs_sub_abs_le_abs_sub (φ (Z w)) (φ (X w₀))
    linarith only [h₁, hM (Z w) (X w₀)]
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map hX hφ.measurable.aestronglyMeasurable,
    integral_map hY hφ.measurable.aestronglyMeasurable, ← integral_sub (hint hX) (hint hY)]
  have hind : Integrable (S.indicator fun _ => M) (P : Measure Ω) :=
    (integrable_const M).indicator hS
  calc
    _ ≤ ∫ w, |φ (X w) - φ (Y w)| ∂(P : Measure Ω) := abs_integral_le_integral_abs
    _ ≤ ∫ w, (η + S.indicator (fun _ => M) w) ∂(P : Measure Ω) := by
      refine integral_mono ((hint hX).sub (hint hY)).abs ((integrable_const η).add hind)
        fun w => ?_
      by_cases hw : w ∈ S
      · change _ ≤ η + S.indicator (fun _ => M) w
        rw [indicator_of_mem hw]
        linarith only [hM (X w) (Y w), hη]
      · change _ ≤ η + S.indicator (fun _ => M) w
        rw [indicator_of_notMem hw, add_zero]
        refine hU _ _ ?_
        by_contra h
        exact hw (subset_toMeasurable _ _ h)
    _ = η + M * (P : Measure Ω).real S := by
      rw [integral_add (integrable_const η) hind, integral_const, integral_indicator_const _ hS]
      simp [mul_comm]
    _ ≤ η + M * ε := by gcongr

/-- If `Y R n` converges in law to `ν' R` for each `R`, `ν' R` converges to `ν`, and
`X n` is close to `Y R n` in probability as `n → ∞` and then `R → ∞`, then `X n` converges in law
to `ν`. -/
theorem tendsto_map_of_approximation [UniformSpace E] [IsCountablyGenerated (𝓤 E)]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ+ → Ω → E} {Y : ℕ → ℕ+ → Ω → E}
    {ν' : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ R n, AEMeasurable (Y R n) P)
    (hYν : ∀ R, Tendsto (fun n => P.map (Y R n)) atTop (𝓝 (ν' R)))
    (hν : Tendsto ν' atTop (𝓝 ν))
    (happ : ∀ U ∈ 𝓤 E, ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      (P : Measure Ω) {w | (X n w, Y R n w) ∉ U} ≤ ENNReal.ofReal ε) :
    Tendsto (fun n => P.map (X n)) atTop (𝓝 ν) := by
  let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hν ⊢
  rintro φ ⟨M, hM⟩ ⟨L, hL⟩
  have hφ := hL.continuous
  obtain ⟨w₀⟩ := P.nonempty
  have hM₀ : 0 ≤ M := dist_nonneg.trans (hM (X 1 w₀) (X 1 w₀))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (4 * (M + 1)) := by positivity
  have hU : {q : E × E | dist (φ q.1) (φ q.2) < ε / 4} ∈ 𝓤 E :=
    hL.uniformContinuous (Metric.dist_mem_uniformity (by positivity : 0 < ε / 4))
  obtain ⟨R, hR₁, hR₂⟩ := ((happ _ hU _ hδ).and
    ((Metric.tendsto_nhds.mp (hν φ ⟨M, hM⟩ ⟨L, hL⟩)) (ε / 4) (by positivity))).exists
  have hYR := (tendsto_iff_forall_lipschitz_integral_tendsto.mp (hYν R)) φ ⟨M, hM⟩ ⟨L, hL⟩
  filter_upwards [hR₁, (Metric.tendsto_nhds.mp hYR) (ε / 4) (by positivity)] with n h₁ h₂
  have h₃ := integral_sub_le_of_close (U := {q : E × E | dist (φ q.1) (φ q.2) < ε / 4}) (hX n)
    (hY R n) hφ hM (by positivity : 0 ≤ ε / 4) hδ.le
    (fun x y h => (show dist (φ x) (φ y) < ε / 4 from h).le) h₁
  have h₄ : M * (ε / (4 * (M + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε, hM₀]
  rw [Real.dist_eq, abs_lt] at h₂ hR₂ ⊢
  obtain ⟨h₅, h₆⟩ := abs_le.mp h₃
  constructor <;> linarith only [h₂.1, h₂.2, hR₂.1, hR₂.2, h₅, h₆, h₄]

end FPPFluctuations.Landscape.InitialProfiles

end
