module

public import FPPFluctuations.Landscape.Main.Single.Test.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransform
import FPPFluctuations.Landscape.Main.Single.Test.Hit
import FPPFluctuations.Landscape.Main.Single.Wedge.GridLaw
import FPPFluctuations.Landscape.Main.Single.Wedge.Singleton
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Tilt.Clipped
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! The finite-grid transform and the outward-drift hitting test (ls:255 and 695–705). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem wedge_hits_iff (f : FiniteWedge) (g : ℝ → ℝ) :
    (∃ x : ℝ, (g x : EReal) ≤ wedgeBarrier f x) ↔
      ∃ x : f.sites, g x ≤ f.height x := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : x ∈ f.sites
    · rw [wedgeBarrier, dite_eq_left h, EReal.coe_le_coe_iff] at hx
      exact ⟨⟨x, h⟩, hx⟩
    · rw [wedgeBarrier, dite_eq_right h, le_bot_iff] at hx
      exact (EReal.coe_ne_bot _ hx).elim
  · rintro ⟨x, hx⟩
    exact ⟨x, by simpa [wedgeBarrier, x.property] using EReal.coe_le_coe hx⟩

private noncomputable def singletonWedge (u v : ℝ) : FiniteWedge :=
  ⟨{u}, Finset.singleton_nonempty _, fun _ => v⟩

private theorem singleton_wedgeBarrier (u v : ℝ) :
    wedgeBarrier (singletonWedge u v) = restrictBarrier {u} (fun _ => (v : EReal)) := by
  classical
  funext x
  by_cases hx : x = u <;> simp [wedgeBarrier, singletonWedge, restrictBarrier, hx]

private theorem wedge_outward_eval_measurable (l m x : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) => outwardPath B l m x) :=
  (((ContinuousMap.measurable_eval x).add measurable_const).add measurable_const)

private theorem wedge_singleTest_finite (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (lam mu : Ioi (0 : ℝ)) :
    singleTest W lam mu (wedgeBarrier f) < ∞ := by
  classical
  let μ : Measure C(ℝ, ℝ) := W
  let S (i : f.sites) (z : ℝ) := {B : C(ℝ, ℝ) | z + outwardPath B lam mu i ≤ f.height i}
  let w (z : ℝ) := ENNReal.ofReal (Real.exp (((lam : ℝ) + mu) * z))
  have hm (i : f.sites) : Measurable (fun z => w z * μ (S i z)) := by
    have hS : MeasurableSet {p : ℝ × C(ℝ, ℝ) |
        p.1 + outwardPath p.2 lam mu i ≤ f.height i} :=
      measurableSet_le (measurable_fst.add ((wedge_outward_eval_measurable lam mu i).comp
        measurable_snd)) measurable_const
    exact ((measurable_const.mul measurable_id).exp.ennreal_ofReal).mul
      (measurable_measure_prodMk_left hS)
  have hi (i : f.sites) : (∫⁻ z, w z * μ (S i z)) < ∞ := by
    have h := singleTest_eq_weighted_hit W lam mu (wedgeBarrier (singletonWedge i (f.height i)))
      (wedgeBarrier_parabolic _)
    simp_rw [wedge_hits_iff] at h
    have hS (z : ℝ) : {B : C(ℝ, ℝ) | ∃ x : (singletonWedge i (f.height i)).sites,
        z + outwardPath B lam mu x ≤ (singletonWedge i (f.height i)).height x} = S i z := by
      ext B
      constructor
      · rintro ⟨⟨x, hx⟩, h⟩
        have he : x = (i : ℝ) := Finset.mem_singleton.mp hx
        simpa [S, singletonWedge, he] using h
      · intro h
        exact ⟨⟨i, Finset.mem_singleton_self _⟩, h⟩
    simp_rw [hS] at h
    rw [← h, singleton_wedgeBarrier, singleTest_singleton_height W hW]
    exact ENNReal.ofReal_lt_top
  rw [singleTest_eq_weighted_hit W lam mu _ (wedgeBarrier_parabolic f)]
  simp_rw [wedge_hits_iff]
  calc
    (∫⁻ z, w z * μ {B | ∃ i : f.sites, z + outwardPath B lam mu i ≤ f.height i}) ≤
        ∫⁻ z, ∑ i : f.sites, w z * μ (S i z) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← Finset.mul_sum]
      gcongr
      have hS : {B | ∃ i : f.sites, z + outwardPath B lam mu i ≤ f.height i} =
          ⋃ i, S i z := by ext B; simp [S]
      rw [hS]
      exact measure_iUnion_fintype_le μ _
    _ < ∞ := by
      rw [lintegral_finsetSum _ (fun i _ => hm i)]
      exact ENNReal.sum_lt_top.mpr (fun i _ => hi i)

private theorem wedge_site_le_radius (f : FiniteWedge) (i : f.sites) :
    |(i : ℝ)| ≤ wedgeRadius f := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs i.property))

private theorem wedge_radius_nonnegative (f : FiniteWedge) : 0 ≤ wedgeRadius f := by
  obtain ⟨i, hi⟩ := f.nonempty
  exact (abs_nonneg i).trans (wedge_site_le_radius f ⟨i, hi⟩)

private noncomputable def gridSite (f : FiniteWedge) (i : f.sites) : wedgeGrid f :=
  ⟨i, by classical simp [wedgeGrid, i.property]⟩

private noncomputable def gridLeft (f : FiniteWedge) : wedgeGrid f :=
  ⟨-wedgeRadius f, by classical simp [wedgeGrid]⟩

private noncomputable def gridRight (f : FiniteWedge) : wedgeGrid f :=
  ⟨wedgeRadius f, by classical simp [wedgeGrid]⟩

private def gridHits (f : FiniteWedge) (z : ℝ) (b : wedgeGrid f → ℝ) : Prop :=
  ∃ i : f.sites, z + b (gridSite f i) ≤ f.height i

private theorem measurable_gridHits (f : FiniteWedge) :
    MeasurableSet {p : ℝ × (wedgeGrid f → ℝ) | gridHits f p.1 p.2} := by
  have he : {p : ℝ × (wedgeGrid f → ℝ) | gridHits f p.1 p.2} =
      ⋃ i : f.sites, {p : ℝ × (wedgeGrid f → ℝ) | p.1 + p.2 (gridSite f i) ≤ f.height i} := by
    ext p
    simp [gridHits]
  rw [he]
  exact MeasurableSet.iUnion fun i => measurableSet_le
    (measurable_fst.add ((measurable_pi_apply _).comp measurable_snd)) measurable_const

private noncomputable def gridWeight (f : FiniteWedge) (l m : ℝ)
    (p : ℝ × (wedgeGrid f → ℝ)) : ℝ := by
  classical
  exact if gridHits f p.1 p.2 then
    Real.exp ((l + m) * p.1 +
      (l * p.2 (gridLeft f) + m * p.2 (gridRight f) - wedgeRadius f * (l ^ 2 + m ^ 2)))
    else 0

private theorem gridWeight_measurable (f : FiniteWedge) (l m : ℝ) :
    Measurable (gridWeight f l m) := by
  classical
  unfold gridWeight
  have hl : Measurable (fun p : ℝ × (wedgeGrid f → ℝ) => p.2 (gridLeft f)) :=
    (measurable_pi_apply _).comp measurable_snd
  have hr : Measurable (fun p : ℝ × (wedgeGrid f → ℝ) => p.2 (gridRight f)) :=
    (measurable_pi_apply _).comp measurable_snd
  exact (((measurable_const.mul measurable_fst).add
    (((measurable_const.mul hl).add (measurable_const.mul hr)).sub
      measurable_const)).exp).piecewise (measurable_gridHits f) measurable_const

private theorem gridWeight_nonneg (f : FiniteWedge) (l m : ℝ) (p : ℝ × (wedgeGrid f → ℝ)) :
    0 ≤ gridWeight f l m p := by
  classical
  unfold gridWeight
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem wedgeTransformIntegrand_real (f : FiniteWedge) (lam mu : Ioi (0 : ℝ))
    (z : ℝ) (w : wedgeGrid f → ℝ) :
    wedgeTransformIntegrand f ⟨((lam : ℝ) : ℂ), lam.property⟩
      ⟨((mu : ℝ) : ℂ), mu.property⟩ z w =
        (gridWeight f lam mu (z, gridBrownian (wedgeGrid f) w) : ℂ) := by
  classical
  have hp : (∃ i : f.sites, z + gridBrownian (wedgeGrid f) w (gridSite f i) ≤ f.height i) ↔
      gridHits f z (gridBrownian (wedgeGrid f) w) := Iff.rfl
  by_cases h : gridHits f z (gridBrownian (wedgeGrid f) w)
  · have hh := hp.mpr h
    unfold wedgeTransformIntegrand gridWeight
    dsimp only [gridSite] at hh
    dsimp only
    rw [ite_eq_left hh, ite_eq_left h, Complex.ofReal_exp]
    congr 1
    simp only [gridLeft, gridRight, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · have hh := mt hp.mp h
    unfold wedgeTransformIntegrand gridWeight
    dsimp only [gridSite] at hh
    dsimp only
    rw [ite_eq_right hh, ite_eq_right h, Complex.ofReal_zero]

private def gridEval (f : FiniteWedge) (B : C(ℝ, ℝ)) (x : wedgeGrid f) : ℝ := B x

private theorem gridEval_measurable (f : FiniteWedge) : Measurable (gridEval f) :=
  Measurable.of_eval fun x => ContinuousMap.measurable_eval (x : ℝ)

private theorem gridWeight_pullback (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (l m z : ℝ) :
    (∫⁻ w, ENNReal.ofReal (gridWeight f l m (z, gridBrownian (wedgeGrid f) w))
        ∂gridGaussian (wedgeGrid f)) =
      ∫⁻ B, ENNReal.ofReal (gridWeight f l m (z, gridEval f B)) ∂(W : Measure C(ℝ, ℝ)) := by
  have hm : Measurable (fun b => ENNReal.ofReal (gridWeight f l m (z, b))) :=
    (gridWeight_measurable f l m).ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map hm (wedge_gridBrownian_measurable _), wedge_gridBrownian_map W hW]
  exact lintegral_map hm (gridEval_measurable f)

private theorem clipped_eq_outward (f : FiniteWedge) (l m : ℝ) (B : C(ℝ, ℝ))
    (i : f.sites) :
    Brownian.addClippedDrifts ⟨wedgeRadius f, wedge_radius_nonnegative f⟩ (2 * l) (2 * m) B i =
      outwardPath B l m i := by
  have hi := abs_le.mp (wedge_site_le_radius f i)
  have hl : max 0 (-(i : ℝ)) ≤ wedgeRadius f :=
    max_le (wedge_radius_nonnegative f) (neg_le.mpr hi.1)
  have hr : max 0 (i : ℝ) ≤ wedgeRadius f := max_le (wedge_radius_nonnegative f) hi.2
  change B i + (2 * l * min (wedgeRadius f) (max 0 (-(i : ℝ))) +
    2 * m * min (wedgeRadius f) (max 0 (i : ℝ))) = _
  rw [min_eq_right hl, min_eq_right hr, outwardPath, max_comm 0 (-(i : ℝ)),
    max_comm 0 (i : ℝ), add_assoc]

private theorem gridWeight_tilt (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (l m z : ℝ) :
    (∫⁻ B, ENNReal.ofReal (gridWeight f l m (z, gridEval f B)) ∂(W : Measure C(ℝ, ℝ))) =
      ENNReal.ofReal (Real.exp ((l + m) * z)) *
        (W : Measure C(ℝ, ℝ)) {B | ∃ i : f.sites, z + outwardPath B l m i ≤ f.height i} := by
  classical
  let μ : Measure C(ℝ, ℝ) := W
  let R : ℝ≥0 := ⟨wedgeRadius f, wedge_radius_nonnegative f⟩
  let T := Brownian.addClippedDrifts R (2 * l) (2 * m)
  let d (B : C(ℝ, ℝ)) := ENNReal.ofReal (Real.exp
    ((2 * l) / 2 * B (-(R : ℝ)) + (2 * m) / 2 * B R -
      ((2 * l) ^ 2 + (2 * m) ^ 2) * R / 4))
  let S := {B | gridHits f z (gridEval f B)}
  let c := ENNReal.ofReal (Real.exp ((l + m) * z))
  have hS : MeasurableSet S := (measurable_gridHits f).preimage
    (measurable_const.prodMk (gridEval_measurable f))
  have hd : Measurable d := by
    unfold d
    exact (((measurable_const.mul (ContinuousMap.measurable_eval _)).add
      (measurable_const.mul (ContinuousMap.measurable_eval _))).sub
      measurable_const).exp.ennreal_ofReal
  have hT : Measurable T := Brownian.measurable_addClippedDrifts _ _ _
  have hmap : μ.map T = μ.withDensity d :=
    Brownian.map_addClippedDrifts_eq_withDensity ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) _ _ _
  have he (B : C(ℝ, ℝ)) : ENNReal.ofReal (gridWeight f l m (z, gridEval f B)) =
      (d * S.indicator (fun _ => c)) B := by
    by_cases h : B ∈ S
    · unfold gridWeight
      rw [ite_eq_left (show gridHits f z (gridEval f B) from h), Pi.mul_apply, indicator_of_mem h]
      unfold d c
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      change (l + m) * z + (l * B (- (wedgeRadius f)) + m * B (wedgeRadius f) -
        wedgeRadius f * (l ^ 2 + m ^ 2)) =
        (2 * l) / 2 * B (-(wedgeRadius f)) + (2 * m) / 2 * B (wedgeRadius f) -
          ((2 * l) ^ 2 + (2 * m) ^ 2) * wedgeRadius f / 4 + (l + m) * z
      ring
    · unfold gridWeight
      rw [ite_eq_right (show ¬ gridHits f z (gridEval f B) from h), Pi.mul_apply,
        indicator_of_notMem h, mul_zero, ENNReal.ofReal_zero]
  have hpre : T ⁻¹' S = {B | ∃ i : f.sites, z + outwardPath B l m i ≤ f.height i} := by
    ext B
    change (∃ i : f.sites, z + T B i ≤ f.height i) ↔ _
    simp_rw [show ∀ i : f.sites, T B i = outwardPath B l m i from clipped_eq_outward f l m B]
    rfl
  change (∫⁻ B, _ ∂μ) = _
  simp_rw [he]
  rw [← lintegral_withDensity_eq_lintegral_mul μ hd (measurable_const.indicator hS),
    ← hmap, lintegral_indicator_const hS, Measure.map_apply hT hS, hpre]

/-- Positive-real normalization of the root's finite-grid transform (ls:255 and 695–705). -/
theorem wedgeTransform_eq_singleTest (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    wedgeTransform f ⟨((lam : ℝ) : ℂ), lam.property⟩
      ⟨((mu : ℝ) : ℂ), mu.property⟩ =
      ((singleTest W lam mu (wedgeBarrier f)).toReal : ℂ) := by
  let ν := gridGaussian (wedgeGrid f)
  let : IsProbabilityMeasure ν := by unfold ν gridGaussian; infer_instance
  let g (p : ℝ × (wedgeGrid f → ℝ)) :=
    gridWeight f lam mu (p.1, gridBrownian (wedgeGrid f) p.2)
  have hg : Measurable g := (gridWeight_measurable f lam mu).comp
    (measurable_fst.prodMk ((wedge_gridBrownian_measurable _).comp measurable_snd))
  have hpos : 0 ≤ᵐ[(volume.prod ν)] g :=
    ae_of_all _ fun p => gridWeight_nonneg f lam mu _
  have heq : (∫⁻ p, ENNReal.ofReal (g p) ∂(volume.prod ν)) =
      singleTest W lam mu (wedgeBarrier f) := by
    rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable,
      singleTest_eq_weighted_hit W lam mu _ (wedgeBarrier_parabolic f)]
    simp_rw [wedge_hits_iff]
    congr 1
    funext z
    exact (gridWeight_pullback W hW f lam mu z).trans (gridWeight_tilt W hW f lam mu z)
  have hint : Integrable g (volume.prod ν) :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).mpr
      (heq ▸ wedge_singleTest_finite W hW f lam mu)⟩
  unfold wedgeTransform
  simp_rw [wedgeTransformIntegrand_real]
  change (∫ z, ∫ w, (g (z, w) : ℂ) ∂ν) = _
  simp_rw [integral_complex_ofReal]
  rw [← integral_prod g hint, integral_eq_lintegral_of_nonneg_ae hpos hg.aestronglyMeasurable, heq]

end FPPFluctuations.Landscape.Single
