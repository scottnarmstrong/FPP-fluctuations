module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Order.Compact

/-! Compact stability and uniform tail clearance for the coupled survival gaps
in the moving-grid argument at ls:475. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private def fillContactMap (side : ContactSide) (x : ℝ) : C(ℝ, ℝ) :=
  ⟨contactPoint side x, by
    cases side
    · change Continuous (fun t : ℝ => x - t)
      fun_prop
    · change Continuous (fun t : ℝ => x + t)
      fun_prop⟩

private theorem fill_continuous_contactMap (side : ContactSide) :
    Continuous (fillContactMap side) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ => contactPoint side p.1 p.2)
  cases side <;> simp only [contactPoint] <;> fun_prop

/-- The Brownian height with its deterministic drift, minus the barrier along one side. -/
noncomputable def rankFillGap (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    (x : ℝ) (g : C(ℝ, ℝ)) (z : ℝ) (B : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  (ContinuousMap.const ℝ z + B + ⟨fun t => 2 * nu.1 * t, by fun_prop⟩) -
    g.comp (fillContactMap side x)

theorem rank_fillGap_apply (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    (x : ℝ) (g : C(ℝ, ℝ)) (z : ℝ) (B : C(ℝ, ℝ)) (t : ℝ) :
    rankFillGap side nu x g z B t = z + B t + 2 * nu.1 * t - g (contactPoint side x t) := by
  simp only [rankFillGap, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, fillContactMap, ContinuousMap.coe_mk]

theorem rank_fillGap_continuous_path (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    (x : ℝ) (g : C(ℝ, ℝ)) (z : ℝ) :
    Continuous (rankFillGap side nu x g z) := by
  unfold rankFillGap
  fun_prop

theorem rank_fillGap_tendsto (side : ContactSide) (nu : Set.Ioi (0 : ℝ)) (B : C(ℝ, ℝ))
    {g : ℕ → C(ℝ, ℝ)} {h : C(ℝ, ℝ)} (hg : Tendsto g atTop (𝓝 h))
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    {z : ℕ → ℝ} {v : ℝ} (hz : Tendsto z atTop (𝓝 v)) :
    Tendsto (fun n => rankFillGap side nu (x n) (g n) (z n) B) atTop
      (𝓝 (rankFillGap side nu a h v B)) := by
  have hc := (fill_continuous_contactMap side).continuousAt.tendsto.comp hx
  have hz' := (ContinuousMap.continuous_const' (X := ℝ) (Y := ℝ)).continuousAt.tendsto.comp hz
  exact ((hz'.add tendsto_const_nhds).add tendsto_const_nhds).sub (hg.compCM hc)

theorem rank_fill_limit_envelope {M c : ℝ} {g : ℕ → C(ℝ, ℝ)} {h : C(ℝ, ℝ)}
    (hg : Tendsto g atTop (𝓝 h)) (hupper : ∀ n y, g n y ≤ M - c * y ^ 2) :
    ∀ y, h y ≤ M - c * y ^ 2 := by
  intro y
  exact le_of_tendsto ((continuous_eval_const y).continuousAt.tendsto.comp hg)
    (Eventually.of_forall fun n => hupper n y)

private theorem fill_time_sub_anchor_le_abs (side : ContactSide) (x t : ℝ) :
    t - |x| ≤ |contactPoint side x t| := by
  cases side with
  | left =>
    change t - |x| ≤ |x - t|
    linarith only [le_abs_self x, neg_le_abs (x - t)]
  | right =>
    change t - |x| ≤ |x + t|
    linarith only [neg_le_abs x, le_abs_self (x + t)]

private theorem fill_eventually_abs_le {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝 b)) :
    ∀ᶠ n in atTop, |u n| ≤ |b| + 1 := by
  have hball := (Metric.tendsto_nhds.mp hu) 1 zero_lt_one
  filter_upwards [hball] with n hn
  rw [Real.dist_eq] at hn
  calc
    |u n| = |u n - b + b| := by rw [sub_add_cancel]
    _ ≤ |u n - b| + |b| := abs_add_le _ _
    _ ≤ |b| + 1 := by linarith only [hn]

private theorem fill_sublinear_lower (B : C(ℝ, ℝ))
    (hB : Tendsto (fun t : ℝ => B t / |t|) atTop (𝓝 0)) :
    ∀ᶠ t : ℝ in atTop, -t < B t := by
  have hnear := (Metric.tendsto_nhds.mp hB) 1 zero_lt_one
  filter_upwards [hnear, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at ht
  have hl := (abs_lt.mp ht).1
  simpa only [neg_one_mul] using (lt_div_iff₀ ht0).mp hl

private theorem fill_tail_gap (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    {M c A L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    {g : C(ℝ, ℝ)} (hupper : ∀ y, g y ≤ M - c * y ^ 2)
    {x z : ℝ} (hx : |x| ≤ A) (hz : -L ≤ z) {B : C(ℝ, ℝ)} {t : ℝ}
    (ht1 : 1 ≤ t) (htA : 2 * A ≤ t) (htc : 4 * (|M| + L + 1) / c ≤ t)
    (hB : -t < B t) :
    0 < rankFillGap side nu x g z B t := by
  have ht : 0 ≤ t := zero_le_one.trans ht1
  have hp := fill_time_sub_anchor_le_abs side x t
  have hp' : t / 2 ≤ |contactPoint side x t| := by linarith only [hp, hx, htA]
  have hs : (t / 2) ^ 2 ≤ (contactPoint side x t) ^ 2 := by
    rw [← sq_abs (contactPoint side x t)]
    exact pow_le_pow_left₀ (by positivity) hp' 2
  have hcs := mul_le_mul_of_nonneg_left hs hc.le
  have hcoef : |M| + L + 1 ≤ c * t / 4 := by
    have := (div_le_iff₀ hc).mp htc
    linarith
  have hquad := mul_le_mul_of_nonneg_right hcoef ht
  have hlin := mul_le_mul_of_nonneg_left ht1 (add_nonneg (abs_nonneg M) hL)
  have htail : M + L + t ≤ c * (contactPoint side x t) ^ 2 := by
    nlinarith only [hcs, hquad, hlin, le_abs_self M]
  have hdrift : 0 ≤ 2 * nu.1 * t := mul_nonneg (mul_nonneg (by norm_num) nu.2.le) ht
  rw [rank_fillGap_apply]
  linarith only [htail, hz, hB, hdrift, hupper (contactPoint side x t)]

/-- Sublinear paths eventually clear every moving barrier above the same positive time cutoff. -/
theorem rank_fill_eventually_tail_pos (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    {M c : ℝ} (hc : 0 < c) {g : ℕ → C(ℝ, ℝ)} (hupper : ∀ n y, g n y ≤ M - c * y ^ 2)
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    {z : ℕ → ℝ} {v : ℝ} (hz : Tendsto z atTop (𝓝 v))
    (B : C(ℝ, ℝ)) (hB : Tendsto (fun t : ℝ => B t / |t|) atTop (𝓝 0)) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop, ∀ t ≥ T, 0 < rankFillGap side nu (x n) (g n) (z n) B t := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp (fill_sublinear_lower B hB)
  let A := |a| + 1
  let L := |v| + 1
  let T := max S (max 1 (max (2 * A) (4 * (|M| + L + 1) / c)))
  have hST : S ≤ T := le_max_left _ _
  have h1T : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hAT : 2 * A ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcT : 4 * (|M| + L + 1) / c ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨T, zero_lt_one.trans_le h1T, ?_⟩
  filter_upwards [fill_eventually_abs_le hx, fill_eventually_abs_le hz] with n hn hz'
  have hz'' : -L ≤ z n := neg_le.mp ((neg_le_abs (z n)).trans hz')
  exact fun t ht => fill_tail_gap side nu hc (by dsimp [L]; positivity) (hupper n)
    hn hz'' (h1T.trans ht) (hAT.trans ht) (hcT.trans ht) (hS t (hST.trans ht))

/-- The positive lift at the Brownian pin extends compact clearance to time zero. -/
theorem rank_fill_eventually_gap_pos (side : ContactSide) (nu : Set.Ioi (0 : ℝ))
    {M c : ℝ} (hc : 0 < c) {g : ℕ → C(ℝ, ℝ)} {h : C(ℝ, ℝ)} (hg : Tendsto g atTop (𝓝 h))
    (hupper : ∀ n y, g n y ≤ M - c * y ^ 2)
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    {z : ℕ → ℝ} {v : ℝ} (hz : Tendsto z atTop (𝓝 v)) (hv : h a < v)
    (B : C(ℝ, ℝ)) (hB0 : B 0 = 0)
    (hB : Tendsto (fun t : ℝ => B t / |t|) atTop (𝓝 0))
    (havoid : ∀ t > 0, 0 < rankFillGap side nu a h v B t) :
    ∀ᶠ n in atTop, ∀ t > 0, 0 < rankFillGap side nu (x n) (g n) (z n) B t := by
  obtain ⟨T, hT, htail⟩ := rank_fill_eventually_tail_pos side nu hc hupper hx hz B hB
  have hzero : 0 < rankFillGap side nu a h v B 0 := by
    have hpoint : contactPoint side a 0 = a := by cases side <;> simp [contactPoint]
    rw [rank_fillGap_apply, hpoint, hB0, add_zero, mul_zero, add_zero, sub_pos]
    exact hv
  have hcompact : MapsTo (rankFillGap side nu a h v B) (Icc 0 T) (Ioi 0) := by
    intro t ht
    rcases ht.1.eq_or_lt with heq | hpos
    · exact heq ▸ hzero
    · exact havoid t hpos
  have hcompact' := (rank_fillGap_tendsto side nu B hg hx hz).eventually
    (ContinuousMap.eventually_mapsTo isCompact_Icc isOpen_Ioi hcompact)
  filter_upwards [hcompact', htail] with n hnear hfar t ht
  rcases le_total t T with htT | hTt
  · exact hnear ⟨ht.le, htT⟩
  · exact hfar t hTt

end FPPFluctuations.Landscape.Rank
