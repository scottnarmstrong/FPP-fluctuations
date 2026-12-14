module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FPPFluctuations.Landscape.Main.Rank.Contact.LiftLog
import FPPFluctuations.Landscape.Main.Rank.Fill.PositiveGap
import FPPFluctuations.Landscape.Main.Rank.Ratio.LogRatio
import FPPFluctuations.Landscape.Main.Rank.Ratio.SideOrder

/-! The canonical contact ratio and convergence at the actual grid heights (ls:477–482). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

noncomputable def rankContactRatio (side : ContactSide) (alpha nu : PositiveParameter)
    (hanu : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c) (h : C(ℝ, ℝ))
    (hupper : ∀ y, h y ≤ M - c * y ^ 2) (x : ℝ) : ℝ :=
  Classical.choose (rank_existsUnique_contactRatio side alpha nu hanu M c hc h hupper x).1

theorem rank_contactRatio_spec (side : ContactSide) (alpha nu : PositiveParameter)
    (hanu : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c) (h : C(ℝ, ℝ))
    (hupper : ∀ y, h y ≤ M - c * y ^ 2) (x : ℝ) :
    let ratio := fun b : ℝ =>
      rankProfileSide side nu x h (h x + b) / rankProfileSide side alpha x h (h x + b)
    let q := rankContactRatio side alpha nu hanu M c hc h hupper x
    Tendsto ratio (𝓝[>] 0) (𝓝 q) ∧ 0 < q ∧
      ∀ b > 0, 0 ≤ Real.log (ratio b) - Real.log q ∧
        Real.log (ratio b) - Real.log q ≤ (nu.1 - alpha.1) * b := by
  have hex := rank_existsUnique_contactRatio side alpha nu hanu M c hc h hupper x
  have hlim := (Classical.choose_spec hex.1).1
  exact ⟨hlim, hex.2 _ hlim⟩

/-- Two parabolic upper bounds for the same profile give the same contact ratio. -/
theorem rank_contactRatio_eq_of_envelope (side : ContactSide) (alpha nu : PositiveParameter)
    (hanu : alpha.1 < nu.1) (h : C(ℝ, ℝ)) (x : ℝ)
    (M c : ℝ) (hc : 0 < c) (hupper : ∀ y, h y ≤ M - c * y ^ 2)
    (M' c' : ℝ) (hc' : 0 < c') (hupper' : ∀ y, h y ≤ M' - c' * y ^ 2) :
    rankContactRatio side alpha nu hanu M c hc h hupper x =
      rankContactRatio side alpha nu hanu M' c' hc' h hupper' x :=
  tendsto_nhds_unique (rank_contactRatio_spec side alpha nu hanu M c hc h hupper x).1
    (rank_contactRatio_spec side alpha nu hanu M' c' hc' h hupper' x).1

/-- Uniform errors of order of the lift allow fixed-lift convergence to pass to contact. -/
theorem rank_contact_tendsto_of_lift_error {f : ℕ → ℝ} {q K : ℝ} (hK : 0 < K)
    {F : ℝ → ℕ → ℝ} {Q : ℝ → ℝ}
    (hF : ∀ b > 0, Tendsto (F b) atTop (𝓝 (Q b)))
    (hf : ∀ b > 0, ∀ n, 0 ≤ F b n - f n ∧ F b n - f n ≤ K * b)
    (hq : ∀ b > 0, 0 ≤ Q b - q ∧ Q b - q ≤ K * b) :
    Tendsto f atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := ε / (4 * K)
  have hb : 0 < b := div_pos hε (mul_pos (by norm_num) hK)
  have hKb : K * b = ε / 4 := by
    dsimp only [b]
    field_simp [hK.ne']
  filter_upwards [Metric.tendsto_nhds.mp (hF b hb) (ε / 2) (half_pos hε)] with n hn
  obtain ⟨hf₁, hf₂⟩ := hf b hb n
  obtain ⟨hq₁, hq₂⟩ := hq b hb
  have hleft : dist (f n) (F b n) ≤ K * b := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg hf₁]
    exact hf₂
  have hright : dist (Q b) q ≤ K * b := by
    rw [Real.dist_eq, abs_of_nonneg hq₁]
    exact hq₂
  have htri := dist_triangle (f n) (F b n) q
  have htri' := dist_triangle (F b n) (Q b) q
  rw [hKb] at hleft hright
  linarith only [htri, htri', hn, hleft, hright]

theorem rank_tendsto_gridSide_ratio_at_contact (side : ContactSide)
    (alpha nu : PositiveParameter) (hanu : alpha.1 < nu.1)
    (M c : ℝ) (hc : 0 < c) (J : ℕ → Finset ℝ) (hJ : rankGridsFill J)
    (g : ℕ → C(ℝ, ℝ)) (h : C(ℝ, ℝ)) (hg : Tendsto g atTop (𝓝 h))
    (hupper : ∀ n y, g n y ≤ M - c * y ^ 2)
    (x : ℕ → ℝ) (a : ℝ) (hx : Tendsto x atTop (𝓝 a)) (q : ℝ)
    (hq : Tendsto (fun b : ℝ =>
      rankProfileSide side nu a h (h a + b) / rankProfileSide side alpha a h (h a + b))
      (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun n =>
      rankGridSide side nu (x n) (J n) (fun j => g n j) (g n (x n)) /
        rankGridSide side alpha (x n) (J n) (fun j => g n j) (g n (x n)))
      atTop (𝓝 q) := by
  let R (b : ℝ) (n : ℕ) :=
    rankGridSide side nu (x n) (J n) (fun j => g n j) (g n (x n) + b) /
      rankGridSide side alpha (x n) (J n) (fun j => g n j) (g n (x n) + b)
  obtain ⟨hqpos, hqerr⟩ :=
    (rank_existsUnique_contactRatio side alpha nu hanu M c hc h
      (rank_fill_limit_envelope hg hupper) a).2 q hq
  have hlog : Tendsto (fun n => Real.log (R 0 n)) atTop (𝓝 (Real.log q)) := by
    refine rank_contact_tendsto_of_lift_error (sub_pos.mpr hanu)
      (F := fun b n => Real.log (R b n))
      (fun b hb => rank_contact_tendsto_grid_lift_log side alpha nu M c hc J hJ
        g h hg hupper x a hx b hb) ?_ hqerr
    intro b hb n
    simpa only [R, add_zero] using
      rank_log_gridSide_ratio_bounds side alpha nu hanu (x n) (J n)
        (fun j => g n j) (g n (x n)) b hb.le
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_log hqpos] at hlim
  refine hlim.congr fun n => ?_
  have hpos (p : PositiveParameter) :
      0 < rankGridSide side p (x n) (J n) (fun j => g n j) (g n (x n)) :=
    rank_gridSide_pos side p (x n) (J n) (fun j => g n j) (g n (x n))
  simpa only [Function.comp_apply, R, add_zero] using Real.exp_log (div_pos (hpos nu) (hpos alpha))

end FPPFluctuations.Landscape.Rank
