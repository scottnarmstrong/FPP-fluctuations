module

public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Glue.Law

/-! Identification of the centered backward path on the canonical product (ls:214–219,
278–282). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- All variance-two, zero-drift two-sided Wiener laws agree. -/
theorem single_wiener_law_unique {U W : ProbabilityMeasure C(ℝ, ℝ)}
    (hU : isTwoSidedWienerVar2 U) (hW : isTwoSidedWienerVar2 W) : U = W := by
  exact (Brownian.eq_brownianLaw_of_is_two_sided_brownian
    ((isTwoSidedWienerVar2_iff_kp2 U).mp hU)).trans
    (Brownian.eq_brownianLaw_of_is_two_sided_brownian
      ((isTwoSidedWienerVar2_iff_kp2 W).mp hW)).symm

/-- Brownian pinning persists on the independent product. -/
theorem ae_single_path_zero (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) :
    ∀ᵐ w ∂singleProductLaw μ W, w.2 0 = 0 := by
  have heval : Measurable (fun w : BrownianField => w.2 0) :=
    (ContinuousMap.measurable_eval 0).comp measurable_snd
  exact (Measure.ae_prod_iff_ae_ae (p := fun w : BrownianField => w.2 0 = 0)
    (measurableSet_eq_fun heval measurable_const)).mpr (Eventually.of_forall fun _ => hW.1)

/-- A real backward value gives the extended-real height change by subtracting it
from the drifted input at the starting point. -/
theorem heightChange_eq_of_backward_value (t : ℝ) (ht : 0 < t) (d x a : ℝ)
    (w : BrownianField) (ha : is_backward_value w.1 w.2 t ht d x a) :
    heightChange t ht univ d x w = ((w.2 x + d * x - a : ℝ) : EReal) := by
  let value (z : ℝ) := w.2 z + d * z - fieldAt w.1 0 t ht x z
  let base := w.2 x + d * x
  change IsGLB (range value) a at ha
  have hterm (z : ℝ) :
      fieldAt w.1 0 t ht x z - w.2 z + w.2 x - d * (z - x) = base - value z := by
    dsimp only [base, value]
    ring
  change (⨆ z : (univ : Set ℝ), ((fieldAt w.1 0 t ht x z - w.2 z + w.2 x -
    d * ((z : ℝ) - x) : ℝ) : EReal)) = ((base - a : ℝ) : EReal)
  simp_rw [hterm]
  apply le_antisymm
  · exact iSup_le fun z => EReal.coe_le_coe (sub_le_sub_left (ha.1 (mem_range_self (z : ℝ))) base)
  · by_contra! h
    obtain ⟨r, hr, hra⟩ := EReal.exists_between_coe_real h
    have hlower : base - r ≤ a := ha.2 (by
      rintro _ ⟨z, rfl⟩
      have hz := (le_iSup (fun u : (univ : Set ℝ) => ((base - value u : ℝ) : EReal))
        ⟨z, mem_univ z⟩).trans hr.le
      exact sub_le_comm.mp (EReal.coe_le_coe_iff.mp hz))
    have hlt : a < base - r := by linarith only [EReal.coe_lt_coe_iff.mp hra]
    exact hlt.not_ge hlower

theorem exists_centeredBackwardPath (μ : FieldLaw) (hμ : criterion_brownian μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t) :
    ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
      (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
      ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
        ∃ a : ℝ, heightChange t ht univ 0 x w = (a : EReal) ∧
          IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z) (w.2 x - a) ∧
          Y w x = w.2 x - a + (heightChange t ht univ 0 0 w).toReal := by
  obtain ⟨U, d₀, hU, _, hcriterion⟩ := hμ
  have hUW := single_wiener_law_unique hU hW
  subst U
  obtain ⟨Y, hY, hlaw, hback⟩ := (hcriterion t ht).1
  refine ⟨Y, hY, hlaw, ?_⟩
  filter_upwards [hback, ae_single_path_zero μ W hW] with w hw hzero
  obtain ⟨b, hb, hYback⟩ := hw
  have hheight0 : heightChange t ht univ 0 0 w = ((-b : ℝ) : EReal) := by
    simpa only [hzero, mul_zero, add_zero, zero_sub] using
      heightChange_eq_of_backward_value t ht 0 0 b w hb
  intro x
  let a := w.2 x - (Y w x + b)
  have hheight : heightChange t ht univ 0 x w = (a : EReal) := by
    simpa only [zero_mul, add_zero, a] using
      heightChange_eq_of_backward_value t ht 0 x (Y w x + b) w (hYback x)
  refine ⟨a, hheight, ?_, ?_⟩
  · have hglb := hYback x
    unfold is_backward_value at hglb
    have heq : w.2 x - a = Y w x + b := by dsimp only [a]; ring
    simpa only [zero_mul, add_zero, heq] using hglb
  · rw [hheight0, EReal.toReal_coe]
    dsimp only [a]
    ring

end FPPFluctuations.Landscape.Single

end
