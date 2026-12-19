module

public import FPPFluctuations.Frozen.Landscape.Defs.TangentCost
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import Mathlib.Data.PNat.Basic
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Units.Equations
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Change of slope chart (landscape.tex, proof of Corollary 10.3, bounded case): the lattice
coordinates shear and the supporting functional changes by `2c(y-x) + c²(t-s)` in the limit. -/

public section

namespace FPPFluctuations.Landscape.Angles

open MeasureTheory Filter Set CurvatureVariance FPPLattice
open FPPFluctuations.Landscape.Lattice
open scoped Topology

/-- Nearby arguments give ratios tending to one for a positive continuous function on a
compact space. -/
theorem angles_ratio_tendsto {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) {p q : ℕ+ → X}
    (h : Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => f (p n) / f (q n)) atTop (𝓝 1) := by
  have hg : Continuous fun z : X × X => f z.1 / f z.2 :=
    (hf.comp continuous_fst).div (hf.comp continuous_snd) fun z => (hpos z.2).ne'
  have hu := CompactSpace.uniformContinuous_of_continuous hg
  rw [Metric.uniformContinuous_iff] at hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := hu ε hε
  filter_upwards [h.eventually_lt_const hδ] with n hn
  have := @hu (p n, q n) (q n, q n) (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hn)
  simpa only [div_self (hpos (q n)).ne'] using this

/-- First- and second-order expansions of the slope cost between two slopes, with intermediate
slopes in the chart. -/
theorem angles_slope_taylor (g : SmoothSlopeCost) (θ θ' : Slope) :
    ∃ ξ η : Slope, dist ξ θ ≤ dist θ' θ ∧ dist η θ ≤ dist θ' θ ∧
      slopeCost g.1 θ' - slopeCost g.1 θ - slopeTilt g θ * ((θ' : ℝ) - θ) =
        slopeCurvature g ξ * ((θ' : ℝ) - θ) ^ 2 / 2 ∧
      slopeTilt g θ' - slopeTilt g θ = slopeCurvature g η * ((θ' : ℝ) - θ) := by
  by_cases hne : (θ : ℝ) = θ'
  · have : θ = θ' := Subtype.ext hne
    subst this
    exact ⟨θ, θ, by simp, by simp, by simp, by simp⟩
  have hsub : uIcc (θ : ℝ) θ' ⊆ Icc (-1) 1 := uIcc_subset_Icc θ.2 θ'.2
  have hdist {ξ : ℝ} (h : ξ ∈ uIcc (θ : ℝ) θ') : dist ξ (θ : ℝ) ≤ dist (θ' : ℝ) θ := by
    rw [dist_comm ξ, dist_comm (θ' : ℝ)]
    exact Real.dist_left_le_of_mem_uIcc h
  obtain ⟨ξ, hξ, hT⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne g.2.contDiffOn
  have hd : Differentiable ℝ (slopeCost g.1) := g.2.differentiable (by decide)
  have hderiv : derivWithin (slopeCost g.1) (uIcc (θ : ℝ) θ') θ = slopeTilt g θ :=
    (hd θ).derivWithin (uniqueDiffOn_uIcc hne _ left_mem_uIcc)
  have hpoly : taylorWithinEval (slopeCost g.1) 1 (uIcc (θ : ℝ) θ') θ θ' =
      slopeCost g.1 θ + slopeTilt g θ * ((θ' : ℝ) - θ) := by
    rw [taylorWithinEval_succ _ 0 _ _ _, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one, hderiv, smul_eq_mul, mul_comm]
  rw [hpoly] at hT
  norm_num [Nat.factorial] at hT
  have hd' : Differentiable ℝ (deriv (slopeCost g.1)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp g.2).2.2.differentiable (by decide)
  obtain ⟨η, hη, hM⟩ : ∃ η ∈ uIcc (θ : ℝ) θ',
      deriv (slopeCost g.1) θ' - deriv (slopeCost g.1) θ =
        deriv (deriv (slopeCost g.1)) η * ((θ' : ℝ) - θ) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨η, hη, h⟩ := exists_deriv_eq_slope (deriv (slopeCost g.1)) hlt
        hd'.continuous.continuousOn hd'.differentiableOn
      refine ⟨η, by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hη, ?_⟩
      rw [h, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    · obtain ⟨η, hη, h⟩ := exists_deriv_eq_slope (deriv (slopeCost g.1)) hlt
        hd'.continuous.continuousOn hd'.differentiableOn
      refine ⟨η, by rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self hη, ?_⟩
      rw [h, ← neg_sub (θ : ℝ) θ', mul_neg, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', neg_sub]
  have hξ' := uIoo_subset_uIcc_self hξ
  refine ⟨⟨ξ, hsub hξ'⟩, ⟨η, hsub hη⟩, hdist hξ', hdist hη, ?_, ?_⟩
  · change _ = iteratedDeriv 2 (slopeCost g.1) ξ * _ / 2
    linarith only [hT]
  · change deriv (slopeCost g.1) θ' - deriv (slopeCost g.1) θ =
      iteratedDeriv 2 (slopeCost g.1) η * _
    rw [hM, iteratedDeriv_succ, iteratedDeriv_one]

end FPPFluctuations.Landscape.Angles

end
