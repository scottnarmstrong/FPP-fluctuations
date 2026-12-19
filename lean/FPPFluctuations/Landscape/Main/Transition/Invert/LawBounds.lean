module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Bounds on probabilities from bounded convergence

If functions with values in `[0, 1]` tend to one on a set, the probability of the set is at
most the limit of their integrals; if they tend to zero off a set, that limit is at most the
probability of the set. Both follow from bounded convergence applied to the minimum,
respectively the maximum, with the indicator (used for ls:737–740).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem lawBounds_integrable {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1) : Integrable g μ :=
  (integrable_const (1 : ℝ)).mono' hg (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2)

private theorem lawBounds_indicator_mem {β : Type*} (A : Set β) (x : β) :
    A.indicator (1 : β → ℝ) x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ A
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

/-- Functions in `[0, 1]` tending to one on `A`: the probability of `A` is at most the limit of
their integrals. -/
theorem measureReal_le_of_tendsto_one {ψ : ℕ → α → ℝ} {A : Set α} (hA : MeasurableSet A)
    (hψm : ∀ n, AEStronglyMeasurable (ψ n) μ) (hψ : ∀ n x, ψ n x ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun n => ψ n x) atTop (𝓝 1)) {L : ℝ}
    (hL : Tendsto (fun n => ∫ x, ψ n x ∂μ) atTop (𝓝 L)) : μ.real A ≤ L := by
  let g (n : ℕ) (x : α) : ℝ := min (ψ n x) (A.indicator 1 x)
  have hind : AEStronglyMeasurable (A.indicator (1 : α → ℝ)) μ :=
    aestronglyMeasurable_const.indicator hA
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) μ := (hψm n).inf hind
  have hg (n : ℕ) (x : α) : g n x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (hψ n x).1 (lawBounds_indicator_mem A x).1,
      (min_le_left _ _).trans (hψ n x).2⟩
  have hgl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, A.indicator 1 x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hgm
      (integrable_const 1) (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hg n x).1]
      exact (hg n x).2
    · filter_upwards [hlim] with x hx
      by_cases hxA : x ∈ A
      · have h := (hx hxA).min (tendsto_const_nhds (x := (1 : ℝ)))
        simp only [g, indicator_of_mem hxA, Pi.one_apply, min_self] at h ⊢
        exact h
      · simp only [g, indicator_of_notMem hxA]
        exact tendsto_const_nhds.congr fun n => (min_eq_right (hψ n x).1).symm
  rw [integral_indicator_one hA] at hgl
  exact le_of_tendsto_of_tendsto' hgl hL fun n =>
    integral_mono (lawBounds_integrable (hgm n) (hg n))
      (lawBounds_integrable (hψm n) (hψ n)) fun x => min_le_left _ _

/-- Functions in `[0, 1]` tending to zero off `B`: the limit of their integrals is at most the
probability of `B`. -/
theorem le_measureReal_of_tendsto_zero {ψ : ℕ → α → ℝ} {B : Set α} (hB : MeasurableSet B)
    (hψm : ∀ n, AEStronglyMeasurable (ψ n) μ) (hψ : ∀ n x, ψ n x ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ᵐ x ∂μ, x ∉ B → Tendsto (fun n => ψ n x) atTop (𝓝 0)) {L : ℝ}
    (hL : Tendsto (fun n => ∫ x, ψ n x ∂μ) atTop (𝓝 L)) : L ≤ μ.real B := by
  let g (n : ℕ) (x : α) : ℝ := max (ψ n x) (B.indicator 1 x)
  have hind : AEStronglyMeasurable (B.indicator (1 : α → ℝ)) μ :=
    aestronglyMeasurable_const.indicator hB
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) μ := (hψm n).sup hind
  have hg (n : ℕ) (x : α) : g n x ∈ Icc (0 : ℝ) 1 :=
    ⟨(hψ n x).1.trans (le_max_left _ _),
      max_le (hψ n x).2 (lawBounds_indicator_mem B x).2⟩
  have hgl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, B.indicator 1 x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hgm
      (integrable_const 1) (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hg n x).1]
      exact (hg n x).2
    · filter_upwards [hlim] with x hx
      by_cases hxB : x ∈ B
      · simp only [g, indicator_of_mem hxB, Pi.one_apply]
        exact tendsto_const_nhds.congr fun n => (max_eq_right (hψ n x).2).symm
      · have h := (hx hxB).max (tendsto_const_nhds (x := (0 : ℝ)))
        simp only [g, indicator_of_notMem hxB, max_self] at h ⊢
        exact h
  rw [integral_indicator_one hB] at hgl
  exact le_of_tendsto_of_tendsto' hL hgl fun n =>
    integral_mono (lawBounds_integrable (hψm n) (hψ n))
      (lawBounds_integrable (hgm n) (hg n)) fun x => le_max_left _ _

end FPPFluctuations.Landscape.Transition
