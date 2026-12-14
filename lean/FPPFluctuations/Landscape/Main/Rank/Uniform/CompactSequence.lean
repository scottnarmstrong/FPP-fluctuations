module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import FPPFluctuations.Landscape.Main.Single.Class.Compact
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Compactness and escape to infinity in the uniform grid comparison (ls:499). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

theorem rank_uniform_barrier_upper {A γ m : ℝ} {h : C(ℝ, ℝ)}
    (hh : h ∈ rankBarrierClass A γ m) (y : ℝ) :
    h y ≤ A - (1 / A) * y ^ 2 := by
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact hh.1 y

theorem rank_uniform_profile_subsequence (A : Set.Ici (1 : ℝ)) (γ m : ℝ) (hγ : 0 < γ)
    {h : ℕ → C(ℝ, ℝ)} (hh : ∀ n, h n ∈ rankBarrierClass (A : ℝ) γ m) :
    ∃ H ∈ rankBarrierClass (A : ℝ) γ m,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 H) := by
  have hc : IsCompact (rankBarrierClass (A : ℝ) γ m) := by
    rw [rankBarrierClass_eq_holderClass]
    exact Single.isCompact_single_holderClass A γ m hγ
  exact hc.tendsto_subseq hh

theorem rank_uniform_anchor_subsequence_or_escape (a : ℕ → ℝ) :
    (∃ b : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 b)) ∨
      Tendsto (fun n => |a n|) atTop atTop := by
  by_cases h : ∃ R : ℝ, ∃ᶠ n in atTop, a n ∈ Icc (-R) R
  · obtain ⟨R, hR⟩ := h
    obtain ⟨b, _, φ, hφ, hb⟩ := isCompact_Icc.tendsto_subseq' hR
    exact .inl ⟨b, φ, hφ, hb⟩
  · refine .inr (tendsto_atTop.mpr fun R => ?_)
    have hR : ∀ᶠ n in atTop, a n ∉ Icc (-R) R :=
      not_frequently.mp fun hf => h ⟨R, hf⟩
    exact hR.mono fun n hn => le_of_not_ge fun hle => hn (abs_le.mp hle)

theorem rank_uniform_tendsto_perturbed {h g : ℕ → C(ℝ, ℝ)} {H : C(ℝ, ℝ)}
    (hh : Tendsto h atTop (𝓝 H)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hclose : ∀ n y, |g n y - h n y| ≤ r n) :
    Tendsto g atTop (𝓝 H) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hKlim := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hh K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hKlim (ε / 2) (half_pos hε),
    hr.eventually (gt_mem_nhds (half_pos hε))] with n hn hrn y hy
  have hdist : dist (h n y) (g n y) ≤ r n := by
    rw [dist_comm, Real.dist_eq]
    exact hclose n y
  exact (dist_triangle (H y) (h n y) (g n y)).trans_lt
    (by linarith only [hn y hy, hrn, hdist])

theorem rank_uniform_tendsto_abs_site {a x : ℕ → ℝ}
    (ha : Tendsto (fun n => |a n|) atTop atTop) (hclose : ∀ n, |x n - a n| ≤ 1) :
    Tendsto (fun n => |x n|) atTop atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  filter_upwards [ha.eventually_ge_atTop (R + 1)] with n hn
  have htri := dist_triangle (a n) (x n) (0 : ℝ)
  simp only [Real.dist_eq, sub_zero] at htri
  rw [abs_sub_comm (a n) (x n)] at htri
  linarith only [hn, htri, hclose n]

theorem rank_uniform_tendsto_gaussian {x : ℕ → ℝ} (hx : Tendsto (fun n => |x n|) atTop atTop)
    (C d : ℝ) (hd : 0 < d) :
    Tendsto (fun n => C * Real.exp (C * |x n| - d * x n ^ 2)) atTop (𝓝 0) := by
  have hquad : Tendsto (fun n => C * |x n| - d * x n ^ 2) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp hx)
    filter_upwards [hx.eventually_ge_atTop ((C + 1) / d)] with n hn
    have hmul := (div_le_iff₀ hd).mp hn
    have hnon := mul_nonneg (abs_nonneg (x n)) (sub_nonneg.mpr hmul)
    change C * |x n| - d * x n ^ 2 ≤ -|x n|
    rw [← sq_abs (x n)]
    nlinarith only [hnon]
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hquad).const_mul C

end FPPFluctuations.Landscape.Rank
