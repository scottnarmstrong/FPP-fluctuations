module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import Mathlib.Topology.Order.Lattice
public import Mathlib.MeasureTheory.Measure.Tight
import KPZDirectedLandscape.Brownian.Fdd.Increment
import KPZDirectedLandscape.FieldProbability.Evaluation.DenseBorel
import KPZDirectedLandscape.Brownian.Tail.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-! Finite price tests and Brownian scaling for the comparison in Corollary BM
(ls:885–889). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

/-- A capped price test extends to arbitrary finite vectors, including the empty vector. -/
@[expose] noncomputable def km4BpathMinimum {m : ℕ} (u : ℝ) (c : Fin m → ℝ) :
    C((Fin m → ℝ), ℝ) :=
  ⟨fun x => Finset.univ.inf' (Finset.univ_nonempty (α := Option (Fin m)))
      (fun i => i.elim u (fun i => x i - c i)),
    Continuous.finset_inf'_apply _ fun i _ => by
      cases i with
      | none => exact continuous_const
      | some i => exact (continuous_apply i).sub continuous_const⟩

/-- A coordinatewise error bound remains valid after taking the minimum. -/
theorem km4_bpath_minimum_error {ι : Type*} [Finite ι] [Nonempty ι]
    (x y : ι → ℝ) {D : ℝ} (h : ∀ i, |x i - y i| ≤ D) :
    |(⨅ i, x i) - ⨅ i, y i| ≤ D := by
  let := Fintype.ofFinite ι
  classical
  obtain ⟨i, hi⟩ := Finite.exists_min x
  obtain ⟨j, hj⟩ := Finite.exists_min y
  have hx : (⨅ k, x k) = x i := le_antisymm (ciInf_le (Finite.bddBelow_range _) _) (le_ciInf hi)
  have hy : (⨅ k, y k) = y j := le_antisymm (ciInf_le (Finite.bddBelow_range _) _) (le_ciInf hj)
  rw [abs_le, hx, hy]
  exact ⟨by linarith only [hj i, (abs_le.mp (h i)).1],
    by linarith only [hi j, (abs_le.mp (h j)).2]⟩

@[expose] noncomputable def km4BpathScalePath (a b : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => b * f (a * t), by fun_prop⟩

private theorem scalePath_apply (a b : ℝ) (f : C(ℝ, ℝ)) (t : ℝ) :
    km4BpathScalePath a b f t = b * f (a * t) := rfl

theorem km4_bpath_measurable_scalePath (a b : ℝ) : Measurable (km4BpathScalePath a b) := by
  obtain ⟨D, _, _, _, hD⟩ :=
    FieldProbability.exists_countable_dense_field_eval_generators (X := ℝ) dense_univ
  change @Measurable _ _ _ (borel C(ℝ, ℝ)) _
  rw [hD, measurable_comap_iff]
  exact measurable_pi_iff.mpr fun t => (ContinuousMap.measurable_eval (a * t)).const_mul b

/-- Rescaling space and time of a centered two-sided Brownian law multiplies its
diffusion by the time factor and the square of the height factor. -/
theorem km4_bpath_map_scale_brownian (a b : ℝ) (ha : 0 < a) (d e : ℝ≥0)
    (he : (e : ℝ) = b ^ 2 * d * a) :
    (Brownian.brownianLaw d 0 : Measure C(ℝ, ℝ)).map
      (fun f => ⟨fun t => b * f (a * t), by fun_prop⟩ : C(ℝ, ℝ) → C(ℝ, ℝ)) =
      (Brownian.brownianLaw e 0 : Measure C(ℝ, ℝ)) := by
  let W := Brownian.brownianLaw d 0
  let V := W.map (km4BpathScalePath a b)
  change (W : Measure C(ℝ, ℝ)).map (km4BpathScalePath a b) = _
  change (V : Measure C(ℝ, ℝ)) = _
  have hW := Brownian.is_two_sided_brownian_brownianLaw d 0
  have hm := km4_bpath_measurable_scalePath a b
  suffices hh : Brownian.is_two_sided_brownian e 0 V by
    rw [Brownian.eq_brownianLaw_of_is_two_sided_brownian hh]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
    filter_upwards [hW.1] with f hf
    simp only [scalePath_apply, mul_zero, hf]
  · intro s t hst
    have hst' : a * s < a * t := mul_lt_mul_of_pos_left hst ha
    have hinc : Measurable (fun f : C(ℝ, ℝ) => f t - f s) :=
      (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hinc hm]
    have hl := gaussianReal_const_mul (Brownian.hasLaw_increment hW (a * s) (a * t)) b
    let b₂ : ℝ≥0 := ⟨b ^ 2, sq_nonneg b⟩
    have hb₂ : (b₂ : ℝ) = b ^ 2 := rfl
    have hv : b₂ * (d * Real.toNNReal |a * t - a * s|) =
        e * Real.toNNReal (t - s) := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _),
        Real.coe_toNNReal _ (sub_nonneg.mpr hst.le), abs_of_pos (sub_pos.mpr hst'), he, hb₂]
      ring
    change HasLaw _ (gaussianReal (b * (0 * (a * t - a * s)))
      (b₂ * (d * Real.toNNReal |a * t - a * s|))) _ at hl
    rw [hv, zero_mul, mul_zero] at hl
    simpa only [Function.comp_def, scalePath_apply, ← mul_sub, zero_mul] using hl.map_eq
  · intro k s t hst hdisj
    let X (i : Fin k) (f : C(ℝ, ℝ)) := f (t i) - f (s i)
    have hmX (i : Fin k) : Measurable (X i) :=
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    have hhdisj : Pairwise fun i j =>
        Disjoint (Ioo (a * s i) (a * t i)) (Ioo (a * s j) (a * t j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro x ⟨hli, hui⟩ ⟨hlj, huj⟩
      have hdij := Set.disjoint_left.mp (hdisj hij)
      apply @hdij (x / a)
      · exact
        ⟨(lt_div_iff₀ ha).2 (by simpa only [mul_comm (s i) a] using hli),
          (div_lt_iff₀ ha).2 (by simpa only [mul_comm (t i) a] using hui)⟩
      · exact ⟨(lt_div_iff₀ ha).2 (by simpa only [mul_comm (s j) a] using hlj),
          (div_lt_iff₀ ha).2 (by simpa only [mul_comm (t j) a] using huj)⟩
    have hind := (hW.2.2 k (fun i => a * s i) (fun i => a * t i)
      (fun i => mul_lt_mul_of_pos_left (hst i) ha) hhdisj).comp
      (fun _ z => b * z) (fun _ => measurable_id.const_mul b)
    have hind' : iIndepFun (fun i => X i ∘ km4BpathScalePath a b) (W : Measure C(ℝ, ℝ)) := by
      simpa only [Function.comp_def, X, scalePath_apply, mul_sub] using hind
    change iIndepFun X (V : Measure C(ℝ, ℝ))
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmX i).aemeasurable)).2
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (Measurable.of_eval hmX) hm]
    simp_rw [Measure.map_map (hmX _) hm]
    exact hind'.map_fun_eq_pi_map fun i => ((hmX i).comp hm).aemeasurable

/-- Finite minima commute with division by a positive height unit. -/
theorem km4_bpath_iInf_div {ι : Type*} [Finite ι] [Nonempty ι]
    (x : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    (⨅ i, x i) / b = ⨅ i, x i / b := by
  obtain ⟨i, hi⟩ := Finite.exists_min x
  have hx : (⨅ j, x j) = x i :=
    le_antisymm (ciInf_le (Finite.bddBelow_range _) _) (le_ciInf hi)
  rw [hx]
  exact le_antisymm (le_ciInf fun j => div_le_div_of_nonneg_right (hi j) hb.le)
    (ciInf_le (Finite.bddBelow_range _) i)

/-- The compact-window estimate provides an integrable envelope for moving evaluations. -/
theorem km4_bpath_brownian_envelope (R : ℝ≥0) :
    ∃ G : C(ℝ, ℝ) → ℝ, Integrable G (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) ∧
      ∀ f : C(ℝ, ℝ), ∀ x : ℝ, |x| ≤ R → |f x| ≤ G f := by
  let W := Brownian.brownianLaw 2 0
  let G (f : C(ℝ, ℝ)) :=
    Real.exp (Brownian.windowAbsMax 0 0 R f) + Real.exp (Brownian.windowAbsMax (-(R : ℝ)) 0 R f) * 2 +
      |f 0|
  have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
  have hzero : Integrable (fun f : C(ℝ, ℝ) => |f 0|) (W : Measure C(ℝ, ℝ)) := by
    refine (integrable_const (μ := (W : Measure C(ℝ, ℝ))) (0 : ℝ)).congr ?_
    filter_upwards [hW.1] with f hf
    rw [hf, abs_zero]
  have hi (s : ℝ) : Integrable (fun f => Real.exp (Brownian.windowAbsMax s 0 R f))
      (W : Measure C(ℝ, ℝ)) := by
    simpa only [one_mul] using Brownian.integrable_exp_mul_windowAbsMax hW s 1 R
  refine ⟨G, ((hi 0).add ((hi (-(R : ℝ))).mul_const 2)).add hzero, ?_⟩
  intro f x hx
  have hwin (s t : ℝ) (ht : t ∈ Icc 0 (R : ℝ)) :
      |f (s + t) - f s| ≤ Real.exp (Brownian.windowAbsMax s 0 R f) := by
    have hexp : Brownian.windowAbsMax s 0 R f ≤ Real.exp (Brownian.windowAbsMax s 0 R f) :=
      by linarith only [Real.add_one_le_exp (Brownian.windowAbsMax s 0 R f)]
    refine le_trans ?_ hexp
    have h := (Brownian.isGreatest_windowAbsMax s 0 R f).2 ⟨t, ht, rfl⟩
    simpa only [zero_mul, sub_zero] using h
  rcases le_or_gt 0 x with h | h
  · have hh := hwin 0 x ⟨h, (le_abs_self x).trans hx⟩
    rw [zero_add] at hh
    dsimp [G]
    linarith only [hh, abs_sub_abs_le_abs_sub (f x) (f 0),
      (Real.exp_pos (Brownian.windowAbsMax (-(R : ℝ)) 0 R f)).le]
  · have h₁ := hwin (-(R : ℝ)) (x + R) ⟨by linarith only [(abs_le.mp hx).1], by linarith⟩
    have h₂ := hwin (-(R : ℝ)) R ⟨R.coe_nonneg, le_rfl⟩
    rw [show -(R : ℝ) + (x + R) = x by ring] at h₁
    rw [neg_add_cancel, abs_sub_comm] at h₂
    have htri := abs_add_le (f x - f (-(R : ℝ))) (f (-(R : ℝ)) - f 0)
    rw [sub_add_sub_cancel] at htri
    dsimp [G]
    linarith only [h₁, h₂, htri, abs_sub_abs_le_abs_sub (f x) (f 0),
      (Real.exp_pos (Brownian.windowAbsMax 0 0 R f)).le]

theorem km4_bpath_inf_univ {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = ⨅ i, g i := by
  apply le_antisymm
  · exact le_ciInf fun i => Finset.inf'_le _ (Finset.mem_univ i)
  · exact Finset.le_inf' _ _ fun i _ => ciInf_le (Finite.bddBelow_range _) i

/-- Continuity of the uncapped finite price test. -/
@[expose] noncomputable def km4BpathPrice {m : ℕ} [Nonempty (Fin m)] (c : Fin m → ℝ) :
    C((Fin m → ℝ), ℝ) :=
  ⟨fun y => ⨅ i, c i + y i, by
    simp_rw [← km4_bpath_inf_univ]
    exact Continuous.finset_inf'_apply _ fun i _ => continuous_const.add (continuous_apply i)⟩

/-- Moving evaluations of the Brownian comparison converge in the finite price tests. -/
theorem km4_bpath_brownian_moving {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ℕ} [Nonempty (Fin m)] (c x : Fin m → ℝ) (x' : ι → Fin m → ℝ)
    (r : ι → ℝ) (hr : Tendsto r l (𝓝 1)) (hx : ∀ i, Tendsto (fun n => x' n i) l (𝓝 (x i))) :
    Tendsto (fun n => ∫ f : C(ℝ, ℝ), ⨅ i, c i + r n * f (x' n i)
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) l
      (𝓝 (∫ f : C(ℝ, ℝ), ⨅ i, c i + f (x i)
        ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)))) := by
  classical
  let R : ℝ≥0 := (1 + ∑ i, |x i|).toNNReal
  have hR : (R : ℝ) = 1 + ∑ i, |x i| := Real.coe_toNNReal _ (by positivity)
  have hR' (i : Fin m) : |x i| < R := by
    rw [hR]
    have h := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg (x i))
      (Finset.mem_univ i)
    linarith
  obtain ⟨G, hG, henv⟩ := km4_bpath_brownian_envelope R
  apply tendsto_integral_filter_of_dominated_convergence (fun f => (∑ i, |c i|) + 2 * G f)
  · exact Eventually.of_forall fun n => ((km4BpathPrice c).continuous.comp
      (continuous_pi fun i => continuous_const.mul (continuous_eval_const _))).aestronglyMeasurable
  · have hh (i : Fin m) : ∀ᶠ n in l, |x' n i| ≤ R :=
      ((continuous_abs.continuousAt.tendsto.comp (hx i)).eventually (gt_mem_nhds (hR' i))).mono
        fun _ h => h.le
    have hr' : ∀ᶠ n in l, |r n| ≤ 2 := by
      have ht := continuous_abs.continuousAt.tendsto.comp hr
      rw [abs_one] at ht
      exact (ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le
    filter_upwards [eventually_all.2 hh, hr'] with n hn hnr
    exact Eventually.of_forall fun f => by
      obtain ⟨i, hi⟩ := Finite.exists_min (fun i => c i + r n * f (x' n i))
      have he : (⨅ i, c i + r n * f (x' n i)) = c i + r n * f (x' n i) :=
        le_antisymm (ciInf_le (Finite.bddBelow_range _) i) (le_ciInf hi)
      rw [he, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
      · rw [abs_mul]
        exact mul_le_mul hnr (henv f _ (hn i)) (abs_nonneg _) (by norm_num)
  · exact (integrable_const _).add (hG.const_mul 2)
  · refine Eventually.of_forall fun f => ?_
    have ht (i : Fin m) := hr.mul ((f.continuous.continuousAt.tendsto).comp (hx i))
    have ht' : Tendsto (fun n i => r n * f (x' n i)) l (𝓝 fun i => f (x i)) :=
      tendsto_pi_nhds.2 fun i => by simpa only [one_mul, Function.comp_apply] using ht i
    exact (km4BpathPrice c).continuous.continuousAt.tendsto.comp ht'

theorem km4_bpath_integrable_price {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {m : ℕ} [Nonempty (Fin m)] {f : Ω → Fin m → ℝ} (c : Fin m → ℝ)
    (hf : ∀ i, Integrable (fun w => c i + f w i) Q) :
    Integrable (fun w => ⨅ i, c i + f w i) Q := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (hf i).norm) ?_ ?_
  · exact ((km4BpathPrice c).continuous.measurable.comp_aemeasurable
      (.of_eval fun i => by simpa only [add_sub_cancel_left] using (hf i).aemeasurable.sub_const (c i))).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by
      obtain ⟨i, hi⟩ := Finite.exists_min (fun i => c i + f w i)
      have he : (⨅ i, c i + f w i) = c i + f w i :=
        le_antisymm (ciInf_le (Finite.bddBelow_range _) i) (le_ciInf hi)
      rw [he]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (c j + f w j)) (Finset.mem_univ i)

/-- Positive second moment bounds imply integrability of each coordinate. -/
theorem km4_bpath_integrable_eval_of_second (μ : ProbabilityMeasure C(ℝ, ℝ)) (x : ℝ)
    (h : (∫⁻ f, ENNReal.ofReal (|f x| ^ (2 : ℝ)) ∂(μ : Measure C(ℝ, ℝ))) < ∞) :
    Integrable (fun f : C(ℝ, ℝ) => f x) (μ : Measure C(ℝ, ℝ)) := by
  refine ⟨(ContinuousMap.measurable_eval x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono (g := fun f => 1 + ENNReal.ofReal (|f x| ^ (2 : ℝ))) fun f => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (show |f x| ≤ 1 + |f x| ^ (2 : ℝ) by
      rw [Real.rpow_two]
      nlinarith only [sq_nonneg (|f x| - 1 / 2)])).trans_eq
      (by rw [ENNReal.ofReal_add (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _), ENNReal.ofReal_one])
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, h⟩

theorem km4_bpath_brownian_price_scale (a b s : ℝ) (ha : 0 < a) (hb : 0 < b)
    {m : ℕ} [Nonempty (Fin m)] (c : Fin m → ℝ) (y : Fin m → ℤ) :
    (∫ B : C(ℝ, ℝ), ⨅ i, b * c i + s * B (y i)
      ∂(Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ))) / b =
    ∫ B : C(ℝ, ℝ), ⨅ i, c i + (s * Real.sqrt (a / 2) / b) * B ((y i : ℝ) / a)
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  let L := km4BpathScalePath a⁻¹ (Real.sqrt (a / 2))
  have hL : Measurable L := km4_bpath_measurable_scalePath _ _
  have hvar : (1 : ℝ) = Real.sqrt (a / 2) ^ 2 * (2 : ℝ≥0) * a⁻¹ := by
    rw [Real.sq_sqrt (by positivity)]
    norm_num
    field_simp
  have hmap := km4_bpath_map_scale_brownian a⁻¹ (Real.sqrt (a / 2)) (inv_pos.mpr ha) 2 1 (by exact_mod_cast hvar)
  change (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)).map L = _ at hmap
  rw [← hmap, integral_map hL.aemeasurable (Measurable.iInf fun i =>
    ((ContinuousMap.measurable_eval (y i : ℝ)).const_mul s).const_add (b * c i)).aestronglyMeasurable,
    ← integral_div]
  congr 1
  funext B
  rw [km4_bpath_iInf_div _ hb]
  congr 1
  funext i
  change (b * c i + s * (Real.sqrt (a / 2) * B (a⁻¹ * y i))) / b = _
  rw [show a⁻¹ * (y i : ℝ) = (y i : ℝ) / a by ring]
  field_simp

theorem km4_bpath_integral_price_error (μ : ProbabilityMeasure C(ℝ, ℝ))
    {m : ℕ} [Nonempty (Fin m)] (c x y : Fin m → ℝ) (A : ℝ≥0)
    (hint : ∀ z : ℝ, Integrable (fun f : C(ℝ, ℝ) => f z) (μ : Measure C(ℝ, ℝ)))
    (hinc : ∀ z w,
      (∫⁻ f, ENNReal.ofReal (dist (f z) (f w)) ∂(μ : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal ((A : ℝ) * dist z w ^ (1 / 2 : ℝ))) :
    |(∫ f : C(ℝ, ℝ), ⨅ i, c i + f (x i) ∂(μ : Measure C(ℝ, ℝ))) -
      ∫ f : C(ℝ, ℝ), ⨅ i, c i + f (y i) ∂(μ : Measure C(ℝ, ℝ))| ≤
      ∑ i, (A : ℝ) * dist (x i) (y i) ^ (1 / 2 : ℝ) := by
  have htest (z : Fin m → ℝ) :
      Integrable (fun f : C(ℝ, ℝ) => ⨅ i, c i + f (z i)) (μ : Measure C(ℝ, ℝ)) :=
    km4_bpath_integrable_price c fun i => (integrable_const _).add (hint (z i))
  have hi (i : Fin m) : Integrable (fun f : C(ℝ, ℝ) => |f (x i) - f (y i)|) (μ : Measure C(ℝ, ℝ)) :=
    (hint (x i)).sub (hint (y i)) |>.abs
  rw [← integral_sub (htest x) (htest y), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_finsetSum Finset.univ fun i _ => hi i) ?_).trans ?_
  · exact Eventually.of_forall fun f => by
      rw [Real.norm_eq_abs]
      apply km4_bpath_minimum_error
      intro i
      rw [add_sub_add_left_eq_sub]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (f (x j) - f (y j))) (Finset.mem_univ i)
  · rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_le_sum
    intro i _
    have h := hinc (x i) (y i)
    simp_rw [Real.dist_eq] at h
    rw [← Real.dist_eq (x i) (y i)] at h
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall fun _ => abs_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end FPPFluctuations.Landscape.Lattice
