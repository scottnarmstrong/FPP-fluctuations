module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import KPZDirectedLandscape.Frozen.Defs.RightHalfPlane
public import KPZDirectedLandscape.Brownian.Weight.Endpoint
import KPZDirectedLandscape.Brownian.Weight.PastEvent
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Cancellation of the normalized terminal exponential on finite old-side tests
(landscape.tex lines 648–653). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private noncomputable abbrev W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

private theorem wiener : Brownian.is_two_sided_wiener₂ (Brownian.brownianLaw 2 0) :=
  Brownian.is_two_sided_brownian_brownianLaw 2 0

private theorem integral_oldWeight (T : ℝ≥0) (l : ℂ) :
    (∫ f, Brownian.endpointWeight 0 T l f ∂W) = 1 := by
  let X (f : C(ℝ, ℝ)) := f T - f 0
  have hlaw : HasLaw X (gaussianReal 0 (2 * T)) W := by
    simpa only [X, sub_zero, zero_mul, abs_of_nonneg (NNReal.coe_nonneg T), Real.toNNReal_coe]
      using Brownian.hasLaw_increment wiener 0 T
  have hm : complexMGF X W l = Complex.exp ((↑(T : ℝ) : ℂ) * l ^ 2) := by
    rw [complexMGF_gaussianReal hlaw]
    congr 1
    push_cast
    ring
  change (∫ f, Brownian.endpointWeight 0 T l f ∂W) = _
  simp only [Brownian.endpointWeight, zero_add, Complex.exp_sub, div_eq_mul_inv]
  rw [integral_mul_const, show (∫ f, Complex.exp (l * (X f : ℂ)) ∂W) = complexMGF X W l from rfl, hm]
  exact mul_inv_cancel₀ (Complex.exp_ne_zero _)

private def oldFirst (S : Finset ℝ≥0) (h : ℝ≥0 → ℝ) (z : ℝ)
    (t : ℝ≥0) (f : C(ℝ, ℝ)) : Prop :=
  z + (f t - f 0) ≤ h t ∧ ∀ u ∈ S, u < t → h u < z + (f u - f 0)

private theorem measurable_oldFirst (S : Finset ℝ≥0) (h : ℝ≥0 → ℝ) (z : ℝ)
    (t : ℝ≥0) :
    ∃ A : Set C(Icc (0 : ℝ) (t : ℝ), ℝ), MeasurableSet A ∧
      Brownian.window 0 t ⁻¹' A = {f | oldFirst S h z t f} := by
  classical
  let atTime (u : ℝ≥0) (hu : u ≤ t) : Icc (0 : ℝ) (t : ℝ) :=
    ⟨u, u.coe_nonneg, hu⟩
  let e (u : ℝ≥0) (hu : u ≤ t) (f : C(Icc (0 : ℝ) (t : ℝ), ℝ)) := f (atTime u hu)
  let A : Set C(Icc (0 : ℝ) (t : ℝ), ℝ) :=
    {f | z + e t le_rfl f ≤ h t} ∩
      ⋂ u : {u : S // (u : ℝ≥0) < t}, {f | h u.1 < z + e u.1 u.2.le f}
  have he (u : ℝ≥0) (hu : u ≤ t) : Measurable (e u hu) :=
    ContinuousMap.measurable_eval _
  refine ⟨A, (measurableSet_le (measurable_const.add (he t le_rfl)) measurable_const).inter
    (MeasurableSet.iInter fun u => measurableSet_lt measurable_const
      (measurable_const.add (he u.1 u.2.le))), ?_⟩
  ext f
  simp only [A, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_iInter,
    oldFirst]
  have hw (u : ℝ≥0) (hu : u ≤ t) :
      e u hu (Brownian.window 0 t f) = f u - f 0 := by
    change f (0 + (u : ℝ)) - f 0 = _
    rw [zero_add]
  simp_rw [hw]
  exact and_congr_right fun _ => ⟨fun H u hu hut => H ⟨⟨u, hu⟩, hut⟩,
    fun H u => H u.1 u.1.property u.property⟩

private theorem oldFirst_unique {S : Finset ℝ≥0} {h : ℝ≥0 → ℝ} {z : ℝ}
    {f : C(ℝ, ℝ)} {t u : ℝ≥0} (ht : t ∈ S) (hu : u ∈ S)
    (hft : oldFirst S h z t f) (hfu : oldFirst S h z u f) : t = u := by
  rcases lt_trichotomy t u with h | h | h
  · exact (hft.1.not_gt (hfu.2 t ht h)).elim
  · exact h
  · exact (hfu.1.not_gt (hft.2 u hu h)).elim

private theorem oldFirst_exists (S : Finset ℝ≥0) (h : ℝ≥0 → ℝ) (z : ℝ)
    (f : C(ℝ, ℝ)) (H : ∃ t ∈ S, z + (f t - f 0) ≤ h t) :
    ∃ t ∈ S, oldFirst S h z t f := by
  classical
  let P := S.filter fun (t : ℝ≥0) => z + (f t - f 0) ≤ h t
  have hP : P.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := H
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, ht'⟩⟩
  have ht := Finset.mem_filter.mp (Finset.min'_mem P hP)
  refine ⟨P.min' hP, ht.1, ht.2, fun u hu hut => lt_of_not_ge fun hn => ?_⟩
  exact hut.not_ge (Finset.min'_le P u (Finset.mem_filter.mpr ⟨hu, hn⟩))

private theorem integral_hit_oldWeight_le (S : Finset ℝ≥0) (T : ℝ≥0)
    (hT : ∀ t ∈ S, t ≤ T) (h : ℝ≥0 → ℝ) (M z : ℝ) (hh : ∀ t ∈ S, h t ≤ M)
    (lam : RightHalfPlane) :
    ‖∫ f, ({f : C(ℝ, ℝ) | ∃ t ∈ S, z + (f t - f 0) ≤ h t}).indicator
        (fun f => Complex.exp ((lam : ℂ) * z) * Brownian.endpointWeight 0 T lam f) f ∂W‖ ≤
      Real.exp ((lam : ℂ).re * M + (T : ℝ) * max 0 (-((lam : ℂ) ^ 2).re)) := by
  classical
  let l := (lam : ℂ)
  let E (t : ℝ≥0) : Set C(ℝ, ℝ) := {f | oldFirst S h z t f}
  let H : Set C(ℝ, ℝ) := {f | ∃ t ∈ S, z + (f t - f 0) ≤ h t}
  let F (t : ℝ≥0) (f : C(ℝ, ℝ)) := Complex.exp (l * z) * Brownian.endpointWeight 0 t l f
  have hE (t : ℝ≥0) : MeasurableSet (E t) := by
    obtain ⟨A, hA, he⟩ := measurable_oldFirst S h z t
    rw [show E t = Brownian.window 0 t ⁻¹' A from he.symm]
    exact Brownian.measurable_window 0 t hA
  have hi (t u : ℝ≥0) : Integrable ((E t).indicator (F u)) W :=
    ((Brownian.integrable_endpointWeight wiener 0 u l).const_mul _).indicator (hE t)
  have heq (t : ℝ≥0) (ht : t ∈ S) :
      (∫ f, (E t).indicator (F T) f ∂W) = ∫ f, (E t).indicator (F t) f ∂W := by
    obtain ⟨A, hA, he⟩ := measurable_oldFirst S h z t
    simp only [F, indicator_const_mul, integral_const_mul]
    rw [show E t = Brownian.window 0 t ⁻¹' A from he.symm]
    rw [Brownian.integral_indicator_endpointWeight wiener 0 (hT t ht) l hA]
  have hsum (f : C(ℝ, ℝ)) :
      H.indicator (F T) f = ∑ t ∈ S, (E t).indicator (F T) f := by
    by_cases hf : f ∈ H
    · obtain ⟨t, ht, hft⟩ := oldFirst_exists S h z f hf
      rw [indicator_of_mem hf, Finset.sum_eq_single_of_mem t ht, indicator_of_mem (show f ∈ E t from hft)]
      intro u hu hne
      exact indicator_of_notMem (fun (hfu : f ∈ E u) =>
        hne (oldFirst_unique hu ht hfu hft)) _
    · rw [indicator_of_notMem hf]
      exact (Finset.sum_eq_zero fun t ht => indicator_of_notMem
        (fun (hft : f ∈ E t) => hf ⟨t, ht, hft.1⟩) _).symm
  change ‖∫ f, H.indicator (F T) f ∂W‖ ≤ _
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun t _ => hi t T)]
  rw [Finset.sum_congr rfl heq, ← integral_finsetSum _ (fun t _ => hi t t)]
  have hmass : W.real univ = 1 := by simp [Measure.real]
  rw [← mul_one (Real.exp _), ← hmass]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with f
  by_cases hf : f ∈ H
  · obtain ⟨t, ht, hft⟩ := oldFirst_exists S h z f hf
    rw [Finset.sum_eq_single_of_mem t ht, indicator_of_mem (show f ∈ E t from hft)]
    · simp only [F, Brownian.endpointWeight, ← Complex.exp_add, Complex.norm_exp,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, zero_mul, zero_add]
      apply Real.exp_le_exp.mpr
      have hh' := mul_le_mul_of_nonneg_left (hft.1.trans (hh t ht)) lam.property.le
      have hcost : (t : ℝ) * (- (l ^ 2).re) ≤ (T : ℝ) * max 0 (- (l ^ 2).re) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) t.coe_nonneg).trans
          (mul_le_mul_of_nonneg_right (hT t ht) (le_max_left _ _))
      linarith only [hh', hcost]
    · intro u hu hne
      exact indicator_of_notMem (fun (hfu : f ∈ E u) =>
        hne (oldFirst_unique hu ht hfu hft)) _
  · rw [Finset.sum_eq_zero fun t ht => indicator_of_notMem
        (fun (hft : f ∈ E t) => hf ⟨t, ht, hft.1⟩) _, norm_zero]
    positivity

/-- After integrating the increment beyond the first tested hit, the old-side
avoidance is bounded by the free exponential plus one stopped exponential. -/
theorem norm_integral_oldAvoidWeight_le (S : Finset ℝ≥0) (T : ℝ≥0)
    (hT : ∀ t ∈ S, t ≤ T) (h : ℝ≥0 → ℝ) (M z : ℝ) (hh : ∀ t ∈ S, h t ≤ M)
    (lam : RightHalfPlane) :
    ‖∫ f, ({f : C(ℝ, ℝ) | ∀ t ∈ S, h t < z + (f t - f 0)}).indicator
        (fun f => Complex.exp ((lam : ℂ) * z) * Brownian.endpointWeight 0 T lam f) f
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))‖ ≤
      Real.exp ((lam : ℂ).re * z) +
        Real.exp ((lam : ℂ).re * M + (T : ℝ) * max 0 (-((lam : ℂ) ^ 2).re)) := by
  classical
  let H : Set C(ℝ, ℝ) := {f | ∃ t ∈ S, z + (f t - f 0) ≤ h t}
  let F (f : C(ℝ, ℝ)) := Complex.exp ((lam : ℂ) * z) * Brownian.endpointWeight 0 T lam f
  have hH : MeasurableSet H := by
    rw [show H = ⋃ t : S, {f | z + (f t - f 0) ≤ h t} by
      ext f
      simp only [H, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨t, ht, ht'⟩ => ⟨⟨t, ht⟩, ht'⟩, fun ⟨t, ht⟩ => ⟨t, t.property, ht⟩⟩]
    exact MeasurableSet.iUnion fun t => measurableSet_le
      (measurable_const.add ((ContinuousMap.measurable_eval _).sub
        (ContinuousMap.measurable_eval _))) measurable_const
  have he : {f : C(ℝ, ℝ) | ∀ t ∈ S, h t < z + (f t - f 0)} = Hᶜ := by
    ext f
    simp only [H, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_le]
  have hi : Integrable F W := (Brownian.integrable_endpointWeight wiener 0 T _).const_mul _
  change ‖∫ f, ({f : C(ℝ, ℝ) | ∀ t ∈ S, h t < z + (f t - f 0)}).indicator F f ∂W‖ ≤ _
  rw [he, indicator_compl]
  change ‖∫ f, (F f - H.indicator F f) ∂W‖ ≤ _
  rw [integral_sub hi (hi.indicator hH)]
  have hf : (∫ f, F f ∂W) = Complex.exp ((lam : ℂ) * z) := by
    rw [integral_const_mul, integral_oldWeight, mul_one]
  rw [hf]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (integral_hit_oldWeight_le S T hT h M z hh lam))
  simp [Complex.norm_exp, Complex.mul_re]

end FPPFluctuations.Landscape.Transition
