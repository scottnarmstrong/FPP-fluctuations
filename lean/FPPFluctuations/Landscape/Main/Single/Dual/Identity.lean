module

public import FPPFluctuations.Landscape.Main.Single.Dual.Maxima
import FPPFluctuations.Landscape.Main.Single.Backward.Center

/-! Exchange of the forward and backward suprema for finite wedge data (ls:300–305). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem iSup_sub_eq_of_isGLB (v : ℝ → ℝ) (a c : ℝ)
    (hv : IsGLB (range v) a) :
    (⨆ z : (univ : Set ℝ), ((c - v z : ℝ) : EReal)) = ((c - a : ℝ) : EReal) := by
  apply le_antisymm
  · exact iSup_le fun z => EReal.coe_le_coe (sub_le_sub_left (hv.1 (mem_range_self (z : ℝ))) c)
  · by_contra! h
    obtain ⟨r, hr, hra⟩ := EReal.exists_between_coe_real h
    have hlower : c - r ≤ a := hv.2 (by
      rintro _ ⟨z, rfl⟩
      have hz := (le_iSup (fun u : (univ : Set ℝ) => ((c - v u : ℝ) : EReal))
        ⟨z, mem_univ z⟩).trans hr.le
      exact sub_le_comm.mp (EReal.coe_le_coe_iff.mp hz))
    exact (not_lt_of_ge hlower) (by linarith only [EReal.coe_lt_coe_iff.mp hra])

private theorem singleForwardMaximum_eq_of_backward_glb (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) (w : BrownianField) (Y : C(ℝ, ℝ)) (d : ℝ)
    (hback : ∀ x : ℝ,
      IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z) (Y x - d)) :
    singleForwardMaximum t ht f univ w = ((centeredWedgeMaximum f Y + d : ℝ) : EReal) := by
  rw [singleForwardMaximum_eq_iSup_sites, centeredWedgeMaximum_add_eq_iSup_sites, iSup_comm]
  apply iSup_congr
  intro x
  have hobjective (z : ℝ) :
      f.height x + fieldAt w.1 0 t ht x z - w.2 z =
        f.height x - (w.2 z - fieldAt w.1 0 t ht x z) := by ring
  simp_rw [hobjective]
  rw [iSup_sub_eq_of_isGLB _ _ _ (hback x)]
  congr 1
  ring

theorem ae_single_duality (μ : FieldLaw) (hμ : criterion_brownian μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t) :
    ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
      (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
      (∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
        IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
          (Y w x - (heightChange t ht univ 0 0 w).toReal)) ∧
      ∀ f : FiniteWedge, ∀ᵐ w ∂singleProductLaw μ W,
        singleForwardMaximum t ht f univ w =
          ((centeredWedgeMaximum f (Y w) + (heightChange t ht univ 0 0 w).toReal : ℝ) : EReal) := by
  obtain ⟨Y, hY, hlaw, hback⟩ := exists_centeredBackwardPath μ hμ W hW t ht
  have hglb : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
        (Y w x - (heightChange t ht univ 0 0 w).toReal) := by
    filter_upwards [hback] with w hw
    intro x
    obtain ⟨a, _, ha, hcenter⟩ := hw x
    rw [hcenter, add_sub_cancel_right]
    exact ha
  exact ⟨Y, hY, hlaw, hglb, fun f => hglb.mono fun w hw =>
    singleForwardMaximum_eq_of_backward_glb t ht f w (Y w) _ hw⟩

end FPPFluctuations.Landscape.Single

end
