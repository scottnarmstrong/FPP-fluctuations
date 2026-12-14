module

public import FPPFluctuations.Landscape.Main.Rank.Fill.PositiveGap
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest

/-! A strictly negative coupled gap persists on a compact interval and is
detected eventually by filling grids, even with moving anchors (ls:475). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private def fillSiteTime (side : ContactSide) (x j : ℝ) : ℝ :=
  match side with
  | .left => x - j
  | .right => j - x

private theorem fill_contactPoint_siteTime (side : ContactSide) (x j : ℝ) :
    contactPoint side x (fillSiteTime side x j) = j := by
  cases side <;> simp only [contactPoint, fillSiteTime] <;> ring

private theorem fill_siteTime_contactPoint (side : ContactSide) (x t : ℝ) :
    fillSiteTime side x (contactPoint side x t) = t := by
  cases side <;> simp only [contactPoint, fillSiteTime] <;> ring

private theorem fill_siteTime_dist (side : ContactSide) (x j t : ℝ) :
    |fillSiteTime side x j - t| = |j - contactPoint side x t| := by
  cases side with
  | left =>
    change |x - j - t| = |j - (x - t)|
    rw [show x - j - t = -(j - (x - t)) by ring, abs_neg]
  | right =>
    congr 1
    change j - x - t = j - (x + t)
    ring

/-- The Brownian paths satisfying the grid constraints used in the side factor. -/
@[expose] def rankFillGridEvent (side : ContactSide) (nu : PositiveParameter)
    (x : ℝ) (J : Finset ℝ) (g : C(ℝ, ℝ)) (z : ℝ) : Set C(ℝ, ℝ) :=
  {B | ∀ (s : ℝ), 0 < s → ∀ j : J, (j : ℝ) = contactPoint side x s →
    g j < z + B s + 2 * nu.1 * s}

private theorem fill_mem_gridEvent_iff (side : ContactSide) (nu : PositiveParameter)
    (x : ℝ) (J : Finset ℝ) (g : C(ℝ, ℝ)) (z : ℝ) (B : C(ℝ, ℝ)) :
    B ∈ rankFillGridEvent side nu x J g z ↔
      ∀ j : J, 0 < fillSiteTime side x j →
        0 < rankFillGap side nu x g z B (fillSiteTime side x j) := by
  constructor
  · intro hmem j hj
    rw [rank_fillGap_apply, fill_contactPoint_siteTime, sub_pos]
    exact hmem _ hj j (fill_contactPoint_siteTime side x j).symm
  · intro hmem s hs j hj
    have htime : fillSiteTime side x j = s := hj ▸ fill_siteTime_contactPoint side x s
    have hpos := hmem j (htime.symm ▸ hs)
    rwa [htime, rank_fillGap_apply, ← hj, sub_pos] at hpos

theorem rank_fill_measurable_gridEvent (side : ContactSide) (nu : PositiveParameter)
    (x : ℝ) (J : Finset ℝ) (g : C(ℝ, ℝ)) (z : ℝ) :
    MeasurableSet (rankFillGridEvent side nu x J g z) := by
  classical
  have heq : rankFillGridEvent side nu x J g z = ⋂ j : J,
      {B | 0 < fillSiteTime side x j →
        0 < rankFillGap side nu x g z B (fillSiteTime side x j)} := by
    ext B
    rw [mem_iInter]
    exact fill_mem_gridEvent_iff side nu x J g z B
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : 0 < fillSiteTime side x j
  · simp only [hj, true_implies]
    exact (isOpen_lt continuous_const ((continuous_eval_const _).comp
      (rank_fillGap_continuous_path side nu x g z))).measurableSet
  · simp only [hj, false_implies, Set.ofPred_true, MeasurableSet.univ]

theorem rank_fill_mem_gridEvent_of_pos (side : ContactSide) (nu : PositiveParameter)
    (x : ℝ) (J : Finset ℝ) (g : C(ℝ, ℝ)) (z : ℝ) (B : C(ℝ, ℝ))
    (hpos : ∀ s > 0, 0 < rankFillGap side nu x g z B s) :
    B ∈ rankFillGridEvent side nu x J g z := by
  exact (fill_mem_gridEvent_iff side nu x J g z B).mpr fun _ hs => hpos _ hs

private theorem fill_eventually_has_near_site (side : ContactSide)
    {J : ℕ → Finset ℝ} (hJ : rankGridsFill J)
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ j : J n, |fillSiteTime side (x n) j - t| < ε := by
  let y := contactPoint side a t
  let R := |y| + 1
  have hy : Tendsto (fun n => contactPoint side (x n) t) atTop (𝓝 y) := by
    cases side
    · exact hx.sub tendsto_const_nhds
    · exact hx.add tendsto_const_nhds
  have hbounded : ∀ᶠ n in atTop, contactPoint side (x n) t ∈ Icc (-R) R := by
    filter_upwards [Metric.tendsto_nhds.mp hy 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    have hdist := abs_lt.mp hn
    exact ⟨by linarith only [hdist.1, neg_le_abs y], by linarith only [hdist.2, le_abs_self y]⟩
  filter_upwards [hJ R ε hε, hbounded] with n hn hmem
  obtain ⟨j, hj, hj'⟩ := hn _ hmem
  exact ⟨⟨j, hj⟩, (fill_siteTime_dist side (x n) j t).trans_lt hj'⟩

/-- Any strict crossing of the continuum barrier causes eventual grid failure. -/
theorem rank_fill_eventually_not_gridEvent (side : ContactSide) (nu : PositiveParameter)
    {J : ℕ → Finset ℝ} (hJ : rankGridsFill J)
    {g : ℕ → C(ℝ, ℝ)} {h : C(ℝ, ℝ)} (hg : Tendsto g atTop (𝓝 h))
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    {z : ℕ → ℝ} {v : ℝ} (hz : Tendsto z atTop (𝓝 v)) (B : C(ℝ, ℝ))
    {t : ℝ} (ht : 0 < t) (hcross : rankFillGap side nu a h v B t < 0) :
    ∀ᶠ n in atTop, B ∉ rankFillGridEvent side nu (x n) (J n) (g n) (z n) := by
  let gap := rankFillGap side nu a h v B
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ gap ⁻¹' Iio (0 : ℝ)) :=
    isOpen_Ioi.inter (isOpen_Iio.preimage gap.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen t ⟨ht, hcross⟩
  have hr' : 0 < r / 2 := half_pos hr
  have hinside : Icc (t - r / 2) (t + r / 2) ⊆ Ioi (0 : ℝ) ∩ gap ⁻¹' Iio (0 : ℝ) := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hs.1, hs.2, hr]
  have hneg : MapsTo gap (Icc (t - r / 2) (t + r / 2)) (Iio (0 : ℝ)) :=
    fun _ hs => (hinside hs).2
  have hneg' := (rank_fillGap_tendsto side nu B hg hx hz).eventually
    (ContinuousMap.eventually_mapsTo isCompact_Icc isOpen_Iio hneg)
  filter_upwards [hneg', fill_eventually_has_near_site side hJ hx t hr'] with n hn hsite
  obtain ⟨j, hj⟩ := hsite
  have hdist := abs_lt.mp hj
  have hmem : fillSiteTime side (x n) j ∈ Icc (t - r / 2) (t + r / 2) :=
    ⟨by linarith only [hdist.1], by linarith only [hdist.2]⟩
  have hs : 0 < fillSiteTime side (x n) j := (hinside hmem).1
  intro hgrid
  have hpos := (fill_mem_gridEvent_iff side nu (x n) (J n) (g n) (z n) B).mp hgrid j hs
  exact (hn hmem).not_gt hpos

end FPPFluctuations.Landscape.Rank
