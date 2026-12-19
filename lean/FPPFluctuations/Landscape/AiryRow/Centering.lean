module

public import FPPFluctuations.Landscape.AiryRow.RowIdentity
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Units.Taylor
import FPPFluctuations.Lattice.Curv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! The deterministic centering of the lattice row converges locally uniformly to `-y²`
(landscape.tex lines 130–141 and 1082). -/

public section

namespace FPPFluctuations.Landscape.AiryRow

open MeasureTheory Filter Set CurvatureVariance FPPLattice KPZDirectedLandscape
open FPPFluctuations.Landscape.Lattice
open scoped Topology

/-- At a lattice site the centering is minus the normalized Taylor remainder of the shape. -/
private theorem centering_node (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (j : ℤ) :
    let N := ((n : ℕ) : ℝ)
    let a := U.transverse * N ^ ((2 : ℝ) / 3)
    let y := ((j : ℝ) - θ * N) / a
    let η := a * (y - 0) / (N * (1 - 0))
    (tangentCost g θ (vtx (n : ℕ) j) - g.1.1 (point (vtx (n : ℕ) j))) /
        (U.height * N ^ ((1 : ℝ) / 3)) =
      -(N * (1 - 0) * (slopeCost g.1 ((θ : ℝ) + η) - slopeCost g.1 θ - slopeTilt g θ * η) /
        (U.height * N ^ ((1 : ℝ) / 3))) := by
  intro N a y η
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast n.pos
  have ha : 0 < a := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hN _)
  have hη : η = ((j : ℝ) - θ * N) / N := by
    change a * (((j : ℝ) - θ * N) / a - 0) / (N * (1 - 0)) = _
    rw [sub_zero, sub_zero, mul_one, mul_div_cancel₀ _ ha.ne']
  have harg : (θ : ℝ) + η = (j : ℝ) / N := by
    rw [hη]
    field_simp
    ring
  have htan : tangentCost g θ (vtx (n : ℕ) j) =
      slopeCost g.1 θ * N + slopeTilt g θ * ((j : ℝ) - θ * N) := by
    simp [tangentCost, vtx, N]
  rw [harg, norm_point_vtx_eq_mul_slopeCost g.1 (n : ℕ) n.pos j, htan, hη, ← neg_div]
  congr 1
  change _ - N * slopeCost g.1 ((j : ℝ) / N) = _
  field_simp
  ring

/-- The centering converges to the downward parabola in the compact-open topology. -/
theorem airyRowCentering_tendsto (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) (θ : ℕ+ → Slope) :
    Tendsto (fun n => airyRowCentering n g (θ n)
        (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n)))) atTop
      (𝓝 (⟨fun y => -y ^ 2, by fun_prop⟩ : C(ℝ, ℝ))) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R := max 0 R₀
  have hR : 0 ≤ R := le_max_left _ _
  have hscale : Tendsto (fun n : ℕ+ => c * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (2 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).const_mul_atTop hc
  filter_upwards [km4_primal_taylor P g ζ σ hσ hg₂ (R + 1) 1 1 (ε / 4) one_pos (by positivity),
    hscale.eventually (eventually_ge_atTop (max 1 ((2 * R + 1) / (ε / 4))))] with n htaylor hn
  intro y hy
  let U := latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))
  let N := ((n : ℕ) : ℝ)
  let a := U.transverse * N ^ ((2 : ℝ) / 3)
  let x := (θ n : ℝ) * N + a * y
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast n.pos
  have hyR : |y| ≤ R := (hR₀ y hy).trans (le_max_right _ _)
  have haR : max 1 ((2 * R + 1) / (ε / 4)) ≤ a :=
    hn.trans (mul_le_mul_of_nonneg_right (hbounds (θ n)).1 (Real.rpow_nonneg hN.le _))
  have ha₁ : 1 ≤ a := (le_max_left _ _).trans haR
  have ha : 0 < a := one_pos.trans_le ha₁
  have hmesh : (2 * R + 1) / a ≤ ε / 4 :=
    (div_le_comm₀ ha (by positivity)).mpr ((le_max_right _ _).trans haR)
  let d := fun j : ℤ => (tangentCost g (θ n) (vtx (n : ℕ) j) - g.1.1 (point (vtx (n : ℕ) j))) /
    (U.height * N ^ ((1 : ℝ) / 3))
  have hnode (j : ℤ) (hj : j ∈ km4GridCell x) : |d j + y ^ 2| ≤ ε / 2 := by
    let z := ((j : ℝ) - θ n * N) / a
    have hzy : |z - y| ≤ 1 / a := by
      have he : z - y = ((j : ℝ) - x) / a := by
        dsimp only [z, x]
        field_simp
        ring
      rw [he, abs_div, abs_of_pos ha]
      exact div_le_div_of_nonneg_right (km4_grid_cell_dist hj) ha.le
    have hzy₁ : |z - y| ≤ 1 := hzy.trans ((div_le_one ha).mpr ha₁)
    have hz : |z| ≤ R + 1 := by
      have h := abs_add_le (z - y) y
      rw [sub_add_cancel] at h
      linarith only [h, hzy₁, hyR]
    have hbox : (⟨(0, 0, z, 1), zero_lt_one⟩ : R4up) ∈ latticeBox (R + 1) 1 1 := by
      refine ⟨?_, hz, ?_, ?_, ?_⟩
      · change |(0 : ℝ)| ≤ _
        rw [abs_zero]
        positivity
      · change |(0 : ℝ)| ≤ 1
        norm_num
      · change |(1 : ℝ)| ≤ 1
        norm_num
      · change (1 : ℝ) ≤ 1 - 0
        norm_num
    have ht := htaylor (θ n) _ hbox
    dsimp only at ht
    have hd : |d j + z ^ 2| ≤ ε / 4 := by
      have he := centering_node n g (θ n) U j
      dsimp only at he
      dsimp only [d]
      rw [he, ← abs_neg]
      refine le_trans (le_of_eq (congrArg abs ?_)) ht
      dsimp only [z, a, N, U]
      ring
    have hsq : |y ^ 2 - z ^ 2| ≤ ε / 4 := by
      have he : y ^ 2 - z ^ 2 = -((z - y) * (z + y)) := by ring
      rw [he, abs_neg, abs_mul]
      refine (mul_le_mul hzy ((abs_add_le z y).trans (add_le_add hz hyR)) (abs_nonneg _)
        (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) hmesh
      ring
    have he : d j + y ^ 2 = (d j + z ^ 2) + (y ^ 2 - z ^ 2) := by ring
    rw [he]
    linarith only [abs_add_le (d j + z ^ 2) (y ^ 2 - z ^ 2), hd, hsq]
  have hsum : airyRowCentering n g (θ n) U y + y ^ 2 =
      ∑ j ∈ km4GridCell x, linearGridWeight j x * (d j + y ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, km4_grid_weight_sum, one_mul]
    rw [airyRowCentering, airyRow_gridInterp_apply]
  have habs : |airyRowCentering n g (θ n) U y + y ^ 2| ≤ ε / 2 := by
    rw [hsum]
    calc
      _ ≤ ∑ j ∈ km4GridCell x, |linearGridWeight j x * (d j + y ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ km4GridCell x, linearGridWeight j x * (ε / 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hw : 0 ≤ linearGridWeight j x := le_max_left _ _
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hnode j hj) hw
      _ = ε / 2 := by rw [← Finset.sum_mul, km4_grid_weight_sum, one_mul]
  change dist (-y ^ 2) (airyRowCentering n g (θ n) U y) < ε
  rw [dist_comm, Real.dist_eq, sub_neg_eq_add]
  linarith only [habs, hε]

end FPPFluctuations.Landscape.AiryRow

end
