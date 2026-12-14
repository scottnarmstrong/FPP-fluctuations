module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import FPPFluctuations.Landscape.Main.Rank.Bridge.TestLaws
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneConvergence

/-! Finiteness under an upper parabola and monotone exhaustion by filling grids
(ls:259–264, 475, 501). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem rank_profile_eq_single (lam nu : PositiveParameter) (h : C(ℝ, ℝ)) :
    rankProfileTest lam nu h = Single.singleTest (Brownian.brownianLaw 2 0) lam nu
      (fun x => (h x : EReal)) := by
  rw [rankProfileTest, rank_singleTest_eq_lintegral_exp]
  simp only [rank_ereal_exp_eq_payoff]

theorem rank_profileTest_lt_top_of_upper_parabola (lam nu : PositiveParameter)
    (M c : ℝ) (hc : 0 < c) (h : C(ℝ, ℝ)) (hh : ∀ x, h x ≤ M - c * x ^ 2) :
    rankProfileTest lam nu h < ⊤ := by
  let W := Brownian.brownianLaw 2 0
  have hW : isTwoSidedWienerVar2 W := (Single.isTwoSidedWienerVar2_iff_kp2 W).mpr
    (Brownian.is_two_sided_brownian_brownianLaw 2 0)
  obtain ⟨_, _, _, _, htail⟩ := Single.singleTest_tail W hW lam nu c hc
  rw [rank_profile_eq_single]
  exact (htail M (fun x => (h x : EReal)) (fun x => EReal.coe_le_coe (hh x))).1.trans_lt
    ENNReal.ofReal_lt_top

private theorem rank_dense_grid_union (J : ℕ → Finset ℝ) (hfill : rankGridsFill J) :
    Dense (⋃ n, (J n : Set ℝ)) := by
  refine Metric.dense_iff.mpr fun x ε hε => ?_
  have hx : x ∈ Icc (-|x|) |x| := abs_le.mp le_rfl
  obtain ⟨n, hn⟩ := (hfill |x| ε hε).exists
  obtain ⟨j, hj, hjx⟩ := hn x hx
  exact ⟨j, by rwa [Metric.mem_ball, Real.dist_eq], mem_iUnion.mpr ⟨n, hj⟩⟩

private theorem rank_iSup_grid_payoff (lam nu : PositiveParameter) (h B : C(ℝ, ℝ))
    (J : ℕ → Finset ℝ) (hfill : rankGridsFill J) :
    (⨆ n, ⨆ j : J n, rankPayoff lam nu (h j) j B) = ⨆ x : ℝ, rankPayoff lam nu (h x) x B := by
  let f : ℝ → ℝ≥0∞ := fun x => rankPayoff lam nu (h x) x B
  change (⨆ n, ⨆ j : J n, f j) = ⨆ x, f x
  rw [← (rank_dense_grid_union J hfill).ciSup (rank_continuous_payoff_profile lam nu h B)
    ⟨⊤, fun _ _ => le_top⟩]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun j => ?_
    exact le_iSup (fun x : ⋃ n, (J n : Set ℝ) => f x) ⟨j, mem_iUnion.mpr ⟨n, j.property⟩⟩
  · refine iSup_le fun x => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp x.property
    exact le_iSup_of_le n (le_iSup (fun j : J n => f j) ⟨x, hn⟩)

theorem rank_test_grid_exhaustion (lam nu : PositiveParameter) (h : C(ℝ, ℝ))
    (J : ℕ → Finset ℝ) (hmono : Monotone J) (hfill : rankGridsFill J) :
    Tendsto (fun n => rankGridTest lam nu (J n) (fun j => h j)) atTop
      (𝓝 (rankProfileTest lam nu h)) := by
  let W : Measure C(ℝ, ℝ) := Brownian.brownianLaw 2 0
  let a := ENNReal.ofReal (1 / (lam.1 + nu.1))
  let F (n : ℕ) (B : C(ℝ, ℝ)) := ⨆ j : J n, rankPayoff lam nu (h j) j B
  have hF_meas (n : ℕ) : Measurable (F n) :=
    Measurable.iSup fun j => rank_measurable_payoff_path lam nu (h j) j
  have hF_mono : Monotone F := by
    intro m n hmn B
    refine iSup_le fun j => ?_
    exact le_iSup (fun k : J n => rankPayoff lam nu (h k) k B) ⟨j, hmono hmn j.property⟩
  change Tendsto (fun n => a * ∫⁻ B, F n B ∂W) atTop
    (𝓝 (a * ∫⁻ B, ⨆ x : ℝ, rankPayoff lam nu (h x) x B ∂W))
  simp_rw [← rank_iSup_grid_payoff lam nu h _ J hfill]
  rw [lintegral_iSup hF_meas hF_mono, ENNReal.mul_iSup]
  exact tendsto_atTop_iSup fun _ _ hmn =>
    mul_le_mul_right (lintegral_mono (hF_mono hmn)) a

end FPPFluctuations.Landscape.Rank
