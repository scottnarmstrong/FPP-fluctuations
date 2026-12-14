module

public import FPPFluctuations.Landscape.Main.Single.Action.Actions
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Countable samples of the finite-height graph for landscape.tex, line 384. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- A single sequence of finite graph points detects every continuous test upper bound
on the finite-height graph. -/
theorem exists_wedge_finite_graph_samples (h : Barrier) (x₀ r₀ : ℝ)
    (h₀ : h x₀ = (r₀ : EReal)) :
    ∃ p : ℕ → ℝ × ℝ, (∀ n, h (p n).1 = ((p n).2 : EReal)) ∧
      ∀ (g : C(ℝ, ℝ)) (u : EReal),
        (∀ n, (((p n).2 + g (p n).1 : ℝ) : EReal) ≤ u) →
        ∀ x r : ℝ, h x = (r : EReal) → ((r + g x : ℝ) : EReal) ≤ u := by
  let S : Set (ℝ × ℝ) := {q | h q.1 = (q.2 : EReal)}
  let : Nonempty S := ⟨⟨(x₀, r₀), h₀⟩⟩
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense S
  obtain ⟨q, hq⟩ := hcount.exists_eq_range hdense.nonempty
  have hd : DenseRange q := by
    change Dense (range q)
    rw [← hq]
    exact hdense
  refine ⟨fun n => (q n).val, fun n => (q n).property, ?_⟩
  intro g u hu x r hr
  let test : S → EReal := fun y => ((y.val.2 + g y.val.1 : ℝ) : EReal)
  have hc : Continuous test :=
    continuous_coe_real_ereal.comp
      ((continuous_snd.comp continuous_subtype_val).add
        (g.continuous.comp (continuous_fst.comp continuous_subtype_val)))
  have hclosed : IsClosed {y : S | test y ≤ u} := isClosed_le hc continuous_const
  exact hd.induction_on (p := fun y => test y ≤ u) ⟨(x, r), hr⟩ hclosed hu

end FPPFluctuations.Landscape.Single

end
