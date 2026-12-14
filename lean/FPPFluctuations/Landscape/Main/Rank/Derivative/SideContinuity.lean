module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of finite-grid survival in the starting height and all barrier heights.
At the strictly positive side times, singletons have Gaussian measure zero (ls:428). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape.Brownian

/-- Time measured outwards from the contact. -/
@[expose] def rankSideTime : ContactSide → ℝ → ℝ → ℝ
  | .left, x, y => x - y
  | .right, x, y => y - x

theorem rank_eq_contactPoint_iff (side : ContactSide) (x y t : ℝ) :
    y = contactPoint side x t ↔ t = rankSideTime side x y := by
  cases side <;> simp only [contactPoint, rankSideTime] <;> constructor <;> intro h <;> linarith

/-- Survival at the grid sites lying at strictly positive times on the given ray. -/
@[expose] def rankRayEvent (side : ContactSide) (x : ℝ) (J : Finset ℝ)
    (g : J → ℝ) (z m : ℝ) : Set (ℝ≥0 → ℝ) :=
  {q | ∀ j : J, 0 < rankSideTime side x j →
    g j < z + q (Real.toNNReal (rankSideTime side x j)) + m * rankSideTime side x j}

theorem rank_measurableSet_rayEvent (side : ContactSide) (x : ℝ) (J : Finset ℝ)
    (g : J → ℝ) (z m : ℝ) :
    MeasurableSet (rankRayEvent side x J g z m) := by
  rw [show rankRayEvent side x J g z m =
      ⋂ j : J, ⋂ _ : 0 < rankSideTime side x j,
        {q | g j < z + q (Real.toNNReal (rankSideTime side x j)) + m * rankSideTime side x j} by
    ext q
    simp [rankRayEvent]]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const
      ((measurable_const.add (measurable_pi_apply _)).add_const _)

/-- Restrict a full path to its outward ray, reflecting the left ray. -/
@[expose] def rankReadRay (side : ContactSide) (B : C(ℝ, ℝ)) (s : ℝ≥0) : ℝ :=
  match side with
  | .left => B (-(s : ℝ))
  | .right => B s

theorem rank_measurable_readRay (side : ContactSide) : Measurable (rankReadRay side) := by
  cases side <;> exact Measurable.of_eval fun _ => ContinuousMap.measurable_eval _

theorem rank_gridSide_eq_measure_ray (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    (x : ℝ) (J : Finset ℝ) (g : J → ℝ) (z : ℝ) :
    rankGridSide side nu x J g z =
      Real.exp (nu.1 * z) * (brownianLaw 2 0 : Measure C(ℝ, ℝ)).real
        (rankReadRay .right ⁻¹' rankRayEvent side x J g z (2 * nu.1)) := by
  unfold rankGridSide
  congr 2
  ext B
  change (∀ s : ℝ, 0 < s → ∀ j : J, (j : ℝ) = contactPoint side x s →
    g j < z + B s + 2 * nu.1 * s) ↔ _
  constructor
  · intro h j hj
    have he := h _ hj j ((rank_eq_contactPoint_iff side x j _).2 rfl)
    simpa only [rankReadRay, Real.coe_toNNReal _ hj.le] using he
  · intro h s hs j hj
    have he := h j (by rwa [← (rank_eq_contactPoint_iff side x j s).1 hj])
    simpa only [rankReadRay, ← (rank_eq_contactPoint_iff side x j s).1 hj,
      Real.coe_toNNReal _ hs.le] using he

private theorem rank_ae_eval_ne {t : ℝ} (ht : 0 < t) (v : ℝ) :
    ∀ᵐ B ∂(brownianLaw 2 0 : Measure C(ℝ, ℝ)), B t ≠ v := by
  have hW := is_two_sided_brownian_brownianLaw 2 0
  have h := hasLaw_increment hW 0 t
  rw [sub_zero, zero_mul, abs_of_pos ht] at h
  have h' := h.congr (Y := fun B => B t) (by
    filter_upwards [hW.1] with B hB
    rw [hB, sub_zero])
  have : NullSingletonClass (gaussianReal 0 (2 * Real.toNNReal t)) :=
    nullSingletonClass_gaussianReal (by positivity)
  have he : ∀ᵐ y ∂gaussianReal 0 (2 * Real.toNNReal t), y ≠ v := by
    simpa only [ae_iff, not_ne_iff, ofPred_eq_eq_singleton] using
      (measure_singleton v : gaussianReal 0 (2 * Real.toNNReal t) {v} = 0)
  rw [← h'.map_eq] at he
  exact ae_of_ae_map h'.aemeasurable he

theorem rank_continuous_gridSide_joint (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    (x : ℝ) (J : Finset ℝ) :
    Continuous (fun p : (J → ℝ) × ℝ => rankGridSide side nu x J p.1 p.2) := by
  let W : Measure C(ℝ, ℝ) := brownianLaw 2 0
  let A (p : (J → ℝ) × ℝ) :=
    rankReadRay .right ⁻¹' rankRayEvent side x J p.1 p.2 (2 * nu.1)
  have hA (p) : MeasurableSet (A p) :=
    rank_measurable_readRay .right (rank_measurableSet_rayEvent ..)
  have hm : Continuous (fun p => W.real (A p)) := by
    apply continuous_iff_continuousAt.2
    intro p
    simp only [← integral_indicator_one (hA _)]
    let t (j : J) := rankSideTime side x j
    have hne : ∀ᵐ B ∂W, ∀ j : J, 0 < t j →
        p.1 j ≠ p.2 + B (t j) + 2 * nu.1 * t j := by
      rw [ae_all_iff]
      intro j
      by_cases hj : 0 < t j
      · filter_upwards [rank_ae_eval_ne hj (p.1 j - p.2 - 2 * nu.1 * t j)] with B hB _ he
        exact hB (by linarith only [he])
      · exact Eventually.of_forall fun _ h => (hj h).elim
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun q =>
        (measurable_const.indicator (hA q)).aestronglyMeasurable
    · exact Eventually.of_forall fun q => Eventually.of_forall fun B => by
        by_cases h : B ∈ A q <;> simp [h]
    · exact integrable_const _
    · filter_upwards [hne] with B hB
      have hstable : ∀ᶠ q in 𝓝 p, B ∈ A q ↔ B ∈ A p := by
        have htest (j : J) :
            ∀ᶠ q in 𝓝 p, (0 < t j → q.1 j < q.2 + B (t j) + 2 * nu.1 * t j) ↔
              (0 < t j → p.1 j < p.2 + B (t j) + 2 * nu.1 * t j) := by
          by_cases hj : 0 < t j
          · have hl : Continuous (fun q : (J → ℝ) × ℝ => q.1 j) :=
              (continuous_apply j).comp continuous_fst
            have hr : Continuous (fun q : (J → ℝ) × ℝ =>
                q.2 + B (t j) + 2 * nu.1 * t j) := by fun_prop
            rcases lt_or_gt_of_ne (hB j hj) with hp | hp
            · filter_upwards [hl.continuousAt.eventually_lt hr.continuousAt hp] with q hq
              simp only [hj, hq, hp, implies_true]
            · filter_upwards [hr.continuousAt.eventually_lt hl.continuousAt hp] with q hq
              simp only [hj, hq.not_gt, hp.not_gt, imp_false, not_true_eq_false]
          · exact Eventually.of_forall fun _ => by simp [hj]
        rw [← eventually_all] at htest
        filter_upwards [htest] with q hq
        have he (r : (J → ℝ) × ℝ) : B ∈ A r ↔
            ∀ j : J, 0 < t j → r.1 j < r.2 + B (t j) + 2 * nu.1 * t j := by
          change (∀ j : J, 0 < t j → r.1 j <
            r.2 + B (Real.toNNReal (t j)) + 2 * nu.1 * t j) ↔ _
          apply forall_congr'
          intro j
          constructor
          · intro h hj
            simpa only [Real.coe_toNNReal _ hj.le] using h hj
          · intro h hj
            simpa only [Real.coe_toNNReal _ hj.le] using h hj
        rw [he q, he p]
        exact forall_congr' hq
      apply tendsto_const_nhds.congr'
      filter_upwards [hstable] with q hq
      by_cases h : B ∈ A p <;> simp [h, show B ∈ A q ↔ B ∈ A p from hq]
  simp_rw [rank_gridSide_eq_measure_ray]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul hm

end FPPFluctuations.Landscape.Rank
