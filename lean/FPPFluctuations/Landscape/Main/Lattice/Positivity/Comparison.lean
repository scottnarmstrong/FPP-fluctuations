module

public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Positivity.PositiveVariance
import FPPFluctuations.Curvature.Brownian.Join.Comparison
import FPPFluctuations.Curvature.Brownian.Match.Coupling
import FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import FPPFluctuations.Curvature.Lower.Angle.Finw08
import FPPFluctuations.Lattice.Strip.Fields
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! The native ordinary-strip Gaussian comparison on the measurable full-mass domain
where all starting profiles take real values (ls:821–833). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

private theorem km4_exit_measurable (N : ℕ) (q : ℝ) (i : ℤ) :
    Measurable fun w : Config 1 => corLinearExit 0 N q i w := by
  simp_rw [join_corLinearExit_eq_iInf]
  exact Measurable.iInf fun j =>
    (measurable_coe_ennreal_ereal.comp
      (measurable_stripTime 0 N (vtx 0 i) (vtx N j))).add_const _

private theorem km4_exit_real_iff (z : EReal) :
    (∃ a : ℝ, z = (a : EReal)) ↔ z ≠ ⊥ ∧ z ≠ ⊤ := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨EReal.coe_ne_bot a, EReal.coe_ne_top a⟩
  · exact fun ⟨hbot, htop⟩ => ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private theorem km4_real_exit_locus_measurable (N : ℕ) (q : ℝ) :
    MeasurableSet {w : Config 1 | ∀ i : ℤ, ∃ a : ℝ, corLinearExit 0 N q i w = (a : EReal)} := by
  simp only [km4_exit_real_iff, Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun (km4_exit_measurable N q i) measurable_const).compl.inter
      (measurableSet_eq_fun (km4_exit_measurable N q i) measurable_const).compl

/-- At every sufficiently large native scale, one strictly positive variance works for
all admissible ordinary strips, native tilts and priced grids. -/
theorem km4_positive_grid_comparison
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ (ζ : ProbeExponent) (a₀ c C : ℝ), 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ k : ℕ+ in atTop, ∀ θ : Slope, ∃ κ : ℝ, c ≤ κ ∧ κ ≤ C ∧
        ∀ (m : ℕ+) (_hm : admissibleLayers ζ k m) (x : ℝ), |x| ≤ 1 →
        ∀ (j : ℕ+) (y : Fin (j : ℕ) → ℤ),
          let n : ℝ := (k : ℕ) ^ 20
          let W := scaleW g.1 n θ
          let Q := scaleR g.1 n θ
          let V := n ^ (a₀ / 20)
          (j : ℕ) ≤ V →
          (∀ i, |(y i : ℝ)| ≤ V * W) →
          (∀ i i', i < i' → n ^ (-a₀) * W ≤ (y i' : ℝ) - y i) →
          ∀ u : Fin (j : ℕ) → ℝ,
            let N := layerLength k m
            let q := respTilt g.1 k θ x
            let S := {w : Config 1 | ∀ i : ℤ, ∃ a : ℝ,
              corLinearExit 0 (N : ℕ) q i w = (a : EReal)}
            let Q' := P.comap (Subtype.val : S → Config 1)
            let f := fun (w : S) i => (corLinearExit 0 (N : ℕ) q i w.1).toReal
            let A := fun w => ⨅ i, u i + f w (y i) - f w 0
            MeasurableSet S ∧ (∀ᵐ w ∂P, w ∈ S) ∧ Integrable A Q' ∧
            |(∫ w, A w ∂Q') -
              ∫ ξ, ⨅ i, u i + gridWalk ξ (y i)
                ∂gaussIncrLaw (GridEdge ⌈V * W⌉₊) (Real.toNNReal (2 * κ))| ≤
              C * n ^ (-(a₀ / 20)) * Q := by
  obtain ⟨ζ, a₀, c, C, hζ, hζ', ha₀, ha₀', hc, hC, kG, hgauss⟩ :=
    km4_minima_gauss_positive_of_useful F _hU P _hP g.1 _hg
  obtain ⟨_, _, _, _, kT, htilt⟩ := respTilt_slope_scales_of_useful F _hU P _hP g.1 _hg
  obtain ⟨δ, hδ, hderiv⟩ := exists_abs_deriv_slopeCost_le_of_useful F _hU P _hP g.1 _hg (5 / 4)
  refine ⟨⟨ζ, hζ, hζ'⟩, a₀, c, C, ha₀, ha₀', hc, hC, ?_⟩
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually
    (eventually_ge_atTop (max 2 (max kG kT)))] with k hk
  have hk₂ : 2 ≤ (k : ℕ) := by omega
  have hkG : kG ≤ (k : ℕ) := by omega
  have hkT : kT ≤ (k : ℕ) := by omega
  intro θ
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.2
  obtain ⟨κ, hκ, hκC, hcomp⟩ := hgauss k hkG θ hθ
  refine ⟨κ, hκ, hκC, ?_⟩
  intro m hm x hx j y
  dsimp only
  intro hj hy hgap u
  let N := (layerLength k m : ℕ)
  let q := respTilt g.1 k θ x
  let S := {w : Config 1 | ∀ i : ℤ, ∃ a : ℝ, corLinearExit 0 N q i w = (a : EReal)}
  let f (w : Config 1) (i : ℤ) := (corLinearExit 0 N q i w).toReal
  let A (w : Config 1) := ⨅ i, u i + f w (y i) - f w 0
  have hN : 2 ≤ N :=
    (hk₂.trans (Nat.le_self_pow (by norm_num : 19 ≠ 0) k)).trans
      (Nat.le_mul_of_pos_left _ m.2)
  obtain ⟨tq, heq, _, _, htq, _, _⟩ := htilt k hkT θ hθ x hx
  have hq : |q| ≤ g.1.1 (pt2 0 1) - δ := by
    change |respTilt g.1 k θ x| ≤ _
    rw [← heq]
    exact hderiv tq htq
  have hS : MeasurableSet S := km4_real_exit_locus_measurable N q
  have hae : ∀ᵐ w ∂P, w ∈ S := by
    refine (ae_all_iff.mpr fun i => match_exit_finite_of_useful
      F _hU P _hP g.1 _hg tq q δ hδ hq N hN i).mono ?_
    exact fun w hw i => (km4_exit_real_iff _).mpr (hw i)
  let : NeZero (j : ℕ) := ⟨j.2.ne'⟩
  obtain ⟨hA, hcmp⟩ := hcomp m hm.1 hm.2 x hx j hj y hy hgap u f (Or.inr rfl)
  have hrestrict : P.restrict S = P := Measure.restrict_eq_self_of_ae_mem hae
  have hAs : IntegrableOn A S P := by
    unfold IntegrableOn
    rwa [hrestrict]
  have hInt : (∫ w : S, A w.1 ∂P.comap Subtype.val) = ∫ w, A w ∂P := by
    rw [integral_subtype_comap hS A, hrestrict]
  refine ⟨hS, hae, (integrableOn_iff_comap_subtypeVal hS).mp hAs, ?_⟩
  change |(∫ w : S, A w.1 ∂P.comap Subtype.val) - _| ≤ _
  rw [hInt]
  exact hcmp

end FPPFluctuations.Landscape.Lattice
