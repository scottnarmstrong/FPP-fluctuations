module

public import FPPFluctuations.Landscape.Main.Transition.Holomorphic.ZeroExt
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! Identity theorem for separately holomorphic functions on products of right half-planes:
agreement on positive real parameters forces agreement everywhere (landscape.tex §6.3, line 722). -/

public section

open Filter Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- One-variable identity theorem: half-plane holomorphic functions agreeing on the positive real
axis agree on the right half-plane. -/
theorem halfPlaneHolomorphic_eq_of_eq_on_pos_real {f g : RightHalfPlane → ℂ}
    (hf : halfPlaneHolomorphic f) (hg : halfPlaneHolomorphic g)
    (hreal : ∀ x : Set.Ioi (0 : ℝ),
      f ⟨((x : ℝ) : ℂ), x.2⟩ = g ⟨((x : ℝ) : ℂ), x.2⟩) :
    f = g := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), rightHalfPlaneZeroExt f z = rightHalfPlaneZeroExt g z := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        fun x hx => by simpa using hx
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with x hx
    have hx' : 0 < ((x : ℂ)).re := by simpa using hx
    rw [rightHalfPlaneZeroExt_of_re_pos f hx', rightHalfPlaneZeroExt_of_re_pos g hx']
    exact hreal ⟨x, hx⟩
  have h := hf.analyticOnNhd_zeroExt.eqOn_of_preconnected_of_frequently_eq
    hg.analyticOnNhd_zeroExt (convex_halfSpace_re_gt 0).isPreconnected
    (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}) hfreq
  funext z
  simpa only [rightHalfPlaneZeroExt_coe] using h z.2

/-- Separately half-plane holomorphic functions of finitely many parameters that agree at all
positive real parameters agree everywhere (landscape.tex §6.3, line 722). -/
theorem eq_of_separately_halfPlaneHolomorphic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → RightHalfPlane) → ℂ}
    (hF : ∀ z i, halfPlaneHolomorphic (fun w => F (Function.update z i w)))
    (hG : ∀ z i, halfPlaneHolomorphic (fun w => G (Function.update z i w)))
    (hreal : ∀ x : ι → Set.Ioi (0 : ℝ),
      F (fun i => ⟨((x i : ℝ) : ℂ), (x i).2⟩) =
        G (fun i => ⟨((x i : ℝ) : ℂ), (x i).2⟩)) : F = G := by
  have key : ∀ s : Finset ι, ∀ z : ι → RightHalfPlane,
      (∀ i ∉ s, ((z i : ℂ)).im = 0) → F z = G z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      have hz' : z = fun i => ⟨(((⟨(z i : ℂ).re, (z i).2⟩ : Set.Ioi (0 : ℝ)) : ℝ) : ℂ),
          by simpa using (z i).2⟩ := by
        funext i
        apply Subtype.ext
        apply Complex.ext <;> simp [hz i (Finset.notMem_empty i)]
      rw [hz']
      exact hreal _
    | insert a s ha ih =>
      intro z hz
      have h1 := halfPlaneHolomorphic_eq_of_eq_on_pos_real (hF z a) (hG z a) fun x => by
        refine ih _ fun i hi => ?_
        rcases eq_or_ne i a with rfl | hia
        · simp
        · rw [Function.update_of_ne hia]
          exact hz i (by simp [hia, hi])
      simpa using congrFun h1 (z a)
  funext z
  exact key Finset.univ z fun i hi => absurd (Finset.mem_univ i) hi

end FPPFluctuations.Landscape.Transition

end
