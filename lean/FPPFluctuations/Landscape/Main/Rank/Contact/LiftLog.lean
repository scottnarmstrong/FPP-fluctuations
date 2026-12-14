module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FPPFluctuations.Landscape.Main.Rank.Fill.Convergence
import FPPFluctuations.Landscape.Main.Rank.Lift.PositiveSurvival
import FPPFluctuations.Landscape.Main.Rank.Ratio.LogRatio
import Mathlib.Analysis.SpecificLimits.Basic

/-! Positive-lift log ratios and their right limit at contact (ls:477–482). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Choose increasing grids whose mesh vanishes on each compact interval. -/
theorem rank_contact_exists_mono_filling :
    ∃ J : ℕ → Finset ℝ, Monotone J ∧ rankGridsFill J := by
  classical
  have hcover (n : ℕ) : ∃ T : Finset ℝ, ∀ y ∈ Icc (-(n : ℝ)) (n : ℝ),
      ∃ j ∈ T, |j - y| < 1 / ((n : ℝ) + 1) := by
    obtain ⟨s, _, hs, hcov⟩ :=
      (isCompact_Icc (a := -(n : ℝ)) (b := (n : ℝ))).finite_cover_balls
        (show 0 < (1 : ℝ) / ((n : ℝ) + 1) by positivity)
    refine ⟨hs.toFinset, fun y hy => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hy)
    obtain ⟨hjs, hd⟩ := mem_iUnion.mp hj
    exact ⟨j, hs.mem_toFinset.mpr hjs, by
      simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hd⟩
  choose T hT using hcover
  let J (n : ℕ) := (Finset.range (n + 1)).biUnion T
  have hsub {n : ℕ} : T n ⊆ J n := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hj⟩
  refine ⟨J, ?_, ?_⟩
  · intro n m hnm j hj
    obtain ⟨k, hk, hkj⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hnm)), hkj⟩
  · intro R ε hε
    have hR : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R
    have hmesh : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
    filter_upwards [hR, hmesh] with n hn hm y hy
    obtain ⟨j, hj, hjy⟩ := hT n y ⟨(neg_le_neg hn).trans hy.1, hy.2.trans hn⟩
    exact ⟨j, hsub hj, hjy.trans hm⟩

/-- The log ratios on moving grids converge at a fixed positive lift. -/
theorem rank_contact_tendsto_grid_lift_log (side : ContactSide)
    (alpha nu : PositiveParameter) (M c : ℝ) (hc : 0 < c)
    (J : ℕ → Finset ℝ) (hJ : rankGridsFill J)
    (g : ℕ → C(ℝ, ℝ)) (h : C(ℝ, ℝ)) (hg : Tendsto g atTop (𝓝 h))
    (hupper : ∀ n y, g n y ≤ M - c * y ^ 2)
    (x : ℕ → ℝ) (a : ℝ) (hx : Tendsto x atTop (𝓝 a)) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun n => Real.log
      (rankGridSide side nu (x n) (J n) (fun j => g n j) (g n (x n) + b) /
        rankGridSide side alpha (x n) (J n) (fun j => g n j) (g n (x n) + b)))
      atTop (𝓝 (Real.log
        (rankProfileSide side nu a h (h a + b) / rankProfileSide side alpha a h (h a + b)))) := by
  have heval : Tendsto (fun n => g n (x n)) atTop (𝓝 (h a)) :=
    (continuous_eval (F := C(ℝ, ℝ))).continuousAt.tendsto.comp (hg.prodMk_nhds hx)
  have hz := heval.add_const b
  have hv : h a < h a + b := lt_add_of_pos_right _ hb
  obtain ⟨hposA, hA⟩ :=
    rank_tendsto_gridSide_of_filling side alpha M c hc J hJ g h hg hupper x a hx _ _ hz hv
  obtain ⟨hposN, hN⟩ :=
    rank_tendsto_gridSide_of_filling side nu M c hc J hJ g h hg hupper x a hx _ _ hz hv
  exact (Real.continuousAt_log (div_pos hposN hposA).ne').tendsto.comp (hN.div hA hposA.ne')

private theorem rank_contact_lift_log_bounds (side : ContactSide)
    (alpha nu : PositiveParameter) (hanu : alpha.1 < nu.1)
    (M c : ℝ) (hc : 0 < c) (h : C(ℝ, ℝ)) (hupper : ∀ y, h y ≤ M - c * y ^ 2)
    (x : ℝ) (b d : ℝ) (hb : 0 < b) (hbd : b ≤ d) :
    let L := fun s : ℝ => Real.log
      (rankProfileSide side nu x h (h x + s) / rankProfileSide side alpha x h (h x + s))
    0 ≤ L d - L b ∧ L d - L b ≤ (nu.1 - alpha.1) * (d - b) := by
  dsimp only
  obtain ⟨J, _, hJ⟩ := rank_contact_exists_mono_filling
  have hlog (s : ℝ) (hs : 0 < s) :=
    rank_contact_tendsto_grid_lift_log side alpha nu M c hc J hJ (fun _ => h) h
      tendsto_const_nhds (fun _ => hupper) (fun _ => x) x tendsto_const_nhds s hs
  have hlim := (hlog d (hb.trans_le hbd)).sub (hlog b hb)
  have hbounds (n : ℕ) :=
    rank_log_gridSide_ratio_bounds side alpha nu hanu x (J n) (fun j => h j) (h x + b) (d - b)
      (sub_nonneg.mpr hbd)
  have hheight : h x + b + (d - b) = h x + d := by ring
  dsimp only at hbounds
  simp only [hheight] at hbounds
  exact ⟨ge_of_tendsto' hlim (fun n => (hbounds n).1),
    le_of_tendsto' hlim (fun n => (hbounds n).2)⟩

private theorem rank_contact_log_limit {L : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hL : ∀ b d : ℝ, 0 < b → b ≤ d → 0 ≤ L d - L b ∧ L d - L b ≤ K * (d - b)) :
    ∃ ell : ℝ, Tendsto L (𝓝[>] 0) (𝓝 ell) ∧
      ∀ b > 0, 0 ≤ L b - ell ∧ L b - ell ≤ K * b := by
  have habs (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
      dist (L b) (L d) ≤ K * dist b d := by
    rcases le_total b d with h | h
    · obtain ⟨h₁, h₂⟩ := hL b d hb h
      rw [dist_comm (L b), dist_comm b, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg h₁, abs_of_nonneg (sub_nonneg.mpr h)]
      exact h₂
    · obtain ⟨h₁, h₂⟩ := hL d b hd h
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg h₁, abs_of_nonneg (sub_nonneg.mpr h)]
      exact h₂
  have hC : Cauchy ((𝓝[>] (0 : ℝ)).map L) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let δ := ε / K
    have hδ : 0 < δ := div_pos hε hK
    refine ⟨L '' Ioo 0 δ, mem_map.mpr ?_, ?_⟩
    · exact mem_of_superset (Ioo_mem_nhdsGT hδ) (subset_preimage_image L _)
    · rintro _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩
      have hdist : dist b d < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith only [hb.1, hd.2], by linarith only [hd.1, hb.2]⟩
      exact (habs b d hb.1 hd.1).trans_lt ((lt_div_iff₀' hK).mp hdist)
  obtain ⟨ell, hell⟩ := cauchy_map_iff_exists_tendsto.mp hC
  refine ⟨ell, hell, fun b hb => ?_⟩
  have hlim := tendsto_const_nhds.sub hell (a := L b)
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  have hlim' : Tendsto (fun d : ℝ => K * (b - d)) (𝓝[>] 0) (𝓝 (K * b)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub hid (a := b)).const_mul K
  exact ⟨ge_of_tendsto hlim (hI.mono fun d hd => (hL d b hd.1 hd.2.le).1),
    le_of_tendsto_of_tendsto hlim hlim'
      (hI.mono fun d hd => (hL d b hd.1 hd.2.le).2)⟩

theorem rank_existsUnique_contactRatio (side : ContactSide) (alpha nu : PositiveParameter)
    (hanu : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c) (h : C(ℝ, ℝ))
    (hupper : ∀ y, h y ≤ M - c * y ^ 2) (x : ℝ) :
    let ratio := fun b : ℝ =>
      rankProfileSide side nu x h (h x + b) / rankProfileSide side alpha x h (h x + b)
    (∃! q : ℝ, Tendsto ratio (𝓝[>] 0) (𝓝 q)) ∧
      ∀ q : ℝ, Tendsto ratio (𝓝[>] 0) (𝓝 q) →
        0 < q ∧ ∀ b > 0, 0 ≤ Real.log (ratio b) - Real.log q ∧
          Real.log (ratio b) - Real.log q ≤ (nu.1 - alpha.1) * b := by
  intro ratio
  obtain ⟨ell, hell, herror⟩ := rank_contact_log_limit (sub_pos.mpr hanu)
    (rank_contact_lift_log_bounds side alpha nu hanu M c hc h hupper x)
  have hratio : Tendsto ratio (𝓝[>] 0) (𝓝 (Real.exp ell)) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp hell).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
    have hpos (p : PositiveParameter) : 0 < rankProfileSide side p x h (h x + b) :=
      rank_profileSide_pos_of_lift side p M c hc h hupper x _ (lt_add_of_pos_right _ hb)
    exact Real.exp_log (div_pos (hpos nu) (hpos alpha))
  refine ⟨⟨Real.exp ell, hratio, fun q hq => tendsto_nhds_unique hq hratio⟩, ?_⟩
  intro q hq
  rw [tendsto_nhds_unique hq hratio]
  simpa only [Real.log_exp] using And.intro (Real.exp_pos ell) herror

end FPPFluctuations.Landscape.Rank
