module

public import FPPFluctuations.Landscape.Main.Rank.Contact.Contact
import FPPFluctuations.Landscape.Main.Rank.Contact.LiftLog
import Mathlib.Analysis.SpecificLimits.Basic

/-! Continuity of the contact ratio along moving anchors and profiles (ls:482). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_contact_tendsto_profile_lift_log (side : ContactSide)
    (alpha nu : PositiveParameter) (M c : ℝ) (hc : 0 < c)
    (g : ℕ → C(ℝ, ℝ)) (h : C(ℝ, ℝ)) (hg : Tendsto g atTop (𝓝 h))
    (hupper : ∀ n y, g n y ≤ M - c * y ^ 2)
    (x : ℕ → ℝ) (a : ℝ) (hx : Tendsto x atTop (𝓝 a)) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun n => Real.log
      (rankProfileSide side nu (x n) (g n) (g n (x n) + b) /
        rankProfileSide side alpha (x n) (g n) (g n (x n) + b))) atTop
      (𝓝 (Real.log
        (rankProfileSide side nu a h (h a + b) / rankProfileSide side alpha a h (h a + b)))) := by
  obtain ⟨J, _, hJ⟩ := rank_contact_exists_mono_filling
  let G (n m : ℕ) := Real.log
    (rankGridSide side nu (x n) (J m) (fun j => g n j) (g n (x n) + b) /
      rankGridSide side alpha (x n) (J m) (fun j => g n j) (g n (x n) + b))
  let L (n : ℕ) := Real.log
    (rankProfileSide side nu (x n) (g n) (g n (x n) + b) /
      rankProfileSide side alpha (x n) (g n) (g n (x n) + b))
  let ell := Real.log
    (rankProfileSide side nu a h (h a + b) / rankProfileSide side alpha a h (h a + b))
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hrow (n : ℕ) : Tendsto (G n) atTop (𝓝 (L n)) :=
    rank_contact_tendsto_grid_lift_log side alpha nu M c hc J hJ (fun _ => g n) (g n)
      tendsto_const_nhds (fun _ => hupper n) (fun _ => x n) (x n) tendsto_const_nhds b hb
  have hex (n : ℕ) : ∃ m ≥ n, dist (G n m) (L n) < δ n := by
    have hδ : 0 < δ n := by dsimp only [δ]; positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hrow n) (δ n) hδ)
    exact ⟨max N n, le_max_right _ _, hN _ (le_max_left _ _)⟩
  choose m hm herr using hex
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono hm tendsto_id
  have hfill : rankGridsFill (J ∘ m) := by
    intro R ε hε
    exact hm_top.eventually (hJ R ε hε)
  have hlim : Tendsto (fun n => G n (m n)) atTop (𝓝 ell) :=
    rank_contact_tendsto_grid_lift_log side alpha nu M c hc (J ∘ m) hfill
      g h hg hupper x a hx b hb
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto L atTop (𝓝 ell)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)] with n hn hgrid
  have hdist : dist (L n) (G n (m n)) < ε / 2 := by
    rw [dist_comm]
    exact (herr n).trans hn
  exact (dist_triangle (L n) (G n (m n)) ell).trans_lt (by linarith only [hdist, hgrid])

theorem rank_tendsto_contactRatio (side : ContactSide) (alpha nu : PositiveParameter)
    (hanu : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c)
    (g : ℕ → C(ℝ, ℝ)) (h : C(ℝ, ℝ)) (hg : Tendsto g atTop (𝓝 h))
    (hupper : ∀ n y, g n y ≤ M - c * y ^ 2) (hh : ∀ y, h y ≤ M - c * y ^ 2)
    (x : ℕ → ℝ) (a : ℝ) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => rankContactRatio side alpha nu hanu M c hc (g n) (hupper n) (x n))
      atTop (𝓝 (rankContactRatio side alpha nu hanu M c hc h hh a)) := by
  let q (n : ℕ) := rankContactRatio side alpha nu hanu M c hc (g n) (hupper n) (x n)
  let r := rankContactRatio side alpha nu hanu M c hc h hh a
  have hspec (n : ℕ) := rank_contactRatio_spec side alpha nu hanu M c hc (g n) (hupper n) (x n)
  have hspec' := rank_contactRatio_spec side alpha nu hanu M c hc h hh a
  have hlog : Tendsto (fun n => Real.log (q n)) atTop (𝓝 (Real.log r)) :=
    rank_contact_tendsto_of_lift_error (sub_pos.mpr hanu)
      (fun b hb => rank_contact_tendsto_profile_lift_log side alpha nu M c hc g h
        hg hupper x a hx b hb)
      (fun b hb n => (hspec n).2.2 b hb) hspec'.2.2
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp hlog
  have hr : 0 < r := hspec'.2.1
  rw [Real.exp_log hr] at hlim
  exact hlim.congr fun n => Real.exp_log (hspec n).2.1

end FPPFluctuations.Landscape.Rank
