module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Landscape.Main.Single.Action.Actions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Single.Output.Quadratic
import FPPFluctuations.Landscape.Main.Single.Output.RandomEnvelope

/-! A common quadratic output envelope for the forward action (ls:237–242). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- One envelope for all initial data with the given curvature and all times up to T. -/
theorem exists_single_output_envelope (μ : FieldLaw) (hμ : criterion_geometry μ)
    (b T : ℝ) (hb : 0 < b) (hT : 0 < T) :
    ∃ b' C : ℝ, 0 < b' ∧ 0 < C ∧ ∃ V : Field → ℝ,
      Measurable V ∧ (∀ K, 0 ≤ V K) ∧
      (∀ a > (0 : ℝ), Integrable (fun K => Real.exp (a * V K)) (μ : Measure Field)) ∧
      ∀ᵐ K ∂(μ : Measure Field), ∀ (q : ℝ) (hq : 0 < q), q ≤ T →
        ∀ (h : Barrier) (M : ℝ), (∀ x : ℝ, h x ≤ ((M - b * x ^ 2 : ℝ) : EReal)) →
        ∀ y : ℝ, forwardAction K 0 q hq h y ≤ ((M + C * (1 + V K) - b' * y ^ 2 : ℝ) : EReal) := by
  obtain ⟨c, A, hc, hA, V, hV, hnonneg, hmoment, hevent⟩ :=
    exists_single_random_output_envelope μ hμ T hT
  obtain ⟨b', C, hb', hC, hquad⟩ :=
    exists_single_output_quadratic b A (T ^ ((2 : ℝ) / 3)) (c / T)
      hb hA (Real.rpow_pos_of_pos hT _) (div_pos hc hT)
  refine ⟨b', C, hb', hC, V, hV, hnonneg, hmoment, ?_⟩
  filter_upwards [hevent] with K hK
  intro q hq hqT h M hh y
  unfold forwardAction
  apply iSup_le
  intro x
  refine (add_le_add_left (hh x) _).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hpoint := hK q hq hqT x y
  have hbound := hquad (V K) x y (hnonneg K)
  rw [div_mul_eq_mul_div] at hbound
  linarith only [hpoint, hbound]

end FPPFluctuations.Landscape.Single

end
