module

public import FPPFluctuations.Landscape.Main.Transition.Cells.Terminal
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Common symmetric terminals, time reflection, and the zero-cell base bound. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private noncomputable abbrev W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

private theorem wiener : Brownian.is_two_sided_brownian 2 0 (Brownian.brownianLaw 2 0) :=
  Brownian.is_two_sided_brownian_brownianLaw 2 0

private theorem gridBarrierTransform_eq_tailSymmetric (h : ℝ → ℝ) (S : Finset ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hS : ∀ x ∈ S, x ∈ Icc (-R) R) (lam mu : RightHalfPlane) :
    gridBarrierTransform h S lam mu =
      ∫ z : ℝ, ∫ f : C(ℝ, ℝ),
        cellPathHit h S 0 (-R) R lam mu (-(R : ℂ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2)) z f
        ∂W := by
  classical
  let K := insert (-R) (insert R S)
  let l : K := ⟨-R, Finset.mem_insert_self _ _⟩
  let r : K := ⟨R, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hs : S ⊆ K := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  rw [gridBarrierTransform_eq_cellTerminal h hs l r (neg_nonpos.mpr hR) hR hS 0 lam mu,
    integral_cellGridHit]
  have hc : ((l : ℝ) : ℂ) * (lam : ℂ) ^ 2 - ((r : ℝ) : ℂ) * (mu : ℂ) ^ 2 =
      -(R : ℂ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2) := by
    dsimp [l, r]
    push_cast
    ring
  simp only [hc, l, r]

/-- Reflection of the spatial grid exchanges the two endpoint tilts. -/
theorem gridBarrierTransform_reflect (h : ℝ → ℝ) (S : Finset ℝ)
    (lam mu : RightHalfPlane) :
    gridBarrierTransform (fun x => h (-x)) (S.image Neg.neg) mu lam =
      gridBarrierTransform h S lam mu := by
  classical
  let R := ∑ x ∈ S, |x|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS (x : ℝ) (hx : x ∈ S) : x ∈ Icc (-R) R := by
    exact abs_le.mp (Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hx)
  have hN (x : ℝ) (hx : x ∈ S.image Neg.neg) : x ∈ Icc (-R) R := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨neg_le_neg (hS y hy).2, by linarith [(hS y hy).1]⟩
  rw [gridBarrierTransform_eq_tailSymmetric _ _ R hR hN,
    gridBarrierTransform_eq_tailSymmetric _ _ R hR hS]
  let rev (f : C(ℝ, ℝ)) := f.comp ⟨Neg.neg, continuous_neg⟩
  have hr : HasLaw rev W W :=
    Brownian.hasLaw_time_reverse (m := 0) wiener (by simpa only [neg_zero] using wiener)
  apply integral_congr_ae
  filter_upwards with z
  let d : ℂ := -(R : ℂ) * ((mu : ℂ) ^ 2 + (lam : ℂ) ^ 2)
  let F := cellPathHit (fun x => h (-x)) (S.image Neg.neg) 0 (-R) R mu lam d z
  have hF : Integrable F W := (integrable_cellPathHit _ _ _ _ _ _ _ _).1 z
  have he (f : C(ℝ, ℝ)) :
      F (rev f) =
        cellPathHit h S 0 (-R) R lam mu (-(R : ℂ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2)) z f := by
    unfold F cellPathHit
    simp only [sub_zero, rev, ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_neg]
    have hh : (∃ x : S.image Neg.neg, z + f (-(x : ℝ)) ≤ h (-(x : ℝ))) ↔
        (∃ x : S, z + f x ≤ h x) := by
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp x.property
        refine ⟨⟨y, hy⟩, ?_⟩
        change -y = (x : ℝ) at he
        rwa [← he, neg_neg] at hx
      · rintro ⟨x, hx⟩
        exact ⟨⟨-(x : ℝ), Finset.mem_image_of_mem Neg.neg x.property⟩, by simpa using hx⟩
    simp only [hh, d]
    congr 2
    ring
  calc
    (∫ f, F f ∂W) = ∫ f, F (rev f) ∂W := by
      calc
        _ = ∫ f, F f ∂W.map rev := by rw [hr.map_eq]
        _ = _ := integral_map hr.aemeasurable (by rw [hr.map_eq]; exact hF.aestronglyMeasurable)
    _ = _ := integral_congr_ae (Eventually.of_forall he)

theorem norm_gridBarrierTransform_zero_base (h : ℝ → ℝ) (S : Finset ℝ)
    (hS : ∀ x ∈ S, x = 0) (M : ℝ) (hh : h 0 ≤ M) (lam mu : RightHalfPlane) :
    ‖gridBarrierTransform h S lam mu‖ ≤
      Real.exp (((lam : ℂ).re + (mu : ℂ).re) * M) / ((lam : ℂ).re + (mu : ℂ).re) := by
  classical
  let a := (lam : ℂ).re + (mu : ℂ).re
  have ha : 0 < a := add_pos lam.property mu.property
  have hI (x : ℝ) (hx : x ∈ S) : x ∈ Icc (-(0 : ℝ)) 0 := by
    simp [hS x hx]
  rw [gridBarrierTransform_eq_tailSymmetric h S 0 le_rfl hI]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (integrable_cellPathHit h S 0 (-0) 0 lam mu
    (-(↑(0 : ℝ) : ℂ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2))).2
  let G := (Iic M).indicator (fun z => Real.exp (a * z))
  have hg : Integrable G := (integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_Iic ha M)
  have hbound (z : ℝ) :
      ‖∫ f, cellPathHit h S 0 (-(0 : ℝ)) 0 lam mu
        (-(↑(0 : ℝ) : ℂ) * ((lam : ℂ) ^ 2 + (mu : ℂ) ^ 2)) z f ∂W‖ ≤ G z := by
    rw [← mul_one (G z), ← show W.real univ = 1 by simp [Measure.real]]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [wiener.1] with f hf
    simp only [cellPathHit, sub_zero, neg_zero, hf, add_zero, Complex.ofReal_zero, zero_mul]
    split_ifs with hs
    · obtain ⟨x, hx⟩ := hs
      rw [hS x x.property, hf, add_zero] at hx
      have hz : z ∈ Iic M := hx.trans hh
      rw [show G z = Real.exp (a * z) from indicator_of_mem hz _]
      simp only [Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, a, add_mul]
      exact le_rfl
    · exact (norm_zero (E := ℂ)).trans_le (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z)
  refine (integral_mono hi.integral_prod_left.norm hg hbound).trans_eq ?_
  rw [integral_indicator measurableSet_Iic, integral_exp_mul_Iic ha]

end FPPFluctuations.Landscape.Transition
