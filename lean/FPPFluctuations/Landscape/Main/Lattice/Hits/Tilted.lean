module

public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Lattice.CorContact.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Hits.Translate
import FPPFluctuations.Landscape.Main.Lattice.Chart.Scales
import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Curvature.Brownian.Defs.Response
import FPPFluctuations.Lattice.CorIncrement.Isometry
import FPPFluctuations.Lattice.CorChart.PassageTime
import CurvatureVariance.Infra.FPP.Model
import CurvatureVariance.Infra.Geodesics.Basic

/-! The tilted strip minimizer tail at a prescribed column (ls:815). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance FPPLattice FPPCurvature Set SimpleGraph Filter
open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Geodesics (walkCost_copy)
open scoped ENNReal NNReal

private theorem km4_tilted_min_reduced
    (g : PtNorm 1) (θ q : ℝ) (N : ℕ) (hN : 1 ≤ N) (j : ℤ) (w : Config 1)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j))
    (p : ℝ) (hp : (p : EReal) = corLinearExit 0 N q 0 w)
    (hmin : (walkCost w π : EReal) - ((q * (j : ℝ) : ℝ) : EReal) =
      corLinearExit 0 N q 0 w) :
    (walkCost w π : ℝ) - tangentLine g θ q (vtx N j) = (regFlat g θ q 0 N 0 w).toReal := by
  let a : ℝ := (N : ℝ) * (slopeCost g θ - q * θ)
  have htangent : tangentLine g θ q (vtx N j) = a + q * (j : ℝ) := by
    change slopeCost g θ * (↑(N : ℤ) : ℝ) + q * ((j : ℝ) - θ * ↑(N : ℤ)) = _
    rw [Int.cast_natCast]
    dsimp [a]
    ring
  have hscore : (walkCost w π : ℝ) - q * (j : ℝ) = p := by
    apply EReal.coe_eq_coe_iff.mp
    rw [EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, hmin, hp]
  have hflat : regFlat g θ q 0 N 0 w = ((p - a : ℝ) : EReal) := by
    rw [corLinearExit_eq_regFlat_add g θ q N hN] at hp
    rw [EReal.coe_sub, hp, EReal.add_sub_cancel_right]
  rw [hflat, EReal.toReal_coe, htangent, ← hscore]
  ring

theorem km4_tilted_hit
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ (θ : ℝ), |θ| ≤ 5 / 4 → ∀ (N : ℕ+) (s : ℕ), 1 ≤ s → s ≤ (N : ℕ) →
        ∀ (i : ℤ) (z : ℝ), 1 ≤ z → let q := deriv (slopeCost g.1) θ
        P {w | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 i) (vtx (N : ℕ) j)),
          corWalkIn (corStripEdges 0 0 (N : ℕ)) π ∧
          (walkCost w π : EReal) - ((q * ((j : ℝ) - i) : ℝ) : EReal) =
            corLinearExit 0 (N : ℕ) q i w ∧
          ∃ x ∈ π.support, x.1 = s ∧
            z * s ^ ((2 : ℝ) / 3) < |transverseOffset θ (x - vtx 0 i)|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  obtain ⟨c, C, β, hc, _hC, hβ, hhit⟩ := km4_native_hit_bound F _hU P _hP g.1 _hg
  obtain ⟨_, K, _, hK, hscale⟩ := (km4_chart_bounds F P _hU _hP g.1 _hg).2
    (5 / 4) (by norm_num)
  refine ⟨c / K ^ β, max C (Real.exp c), β, by positivity,
    (Real.exp_pos _).trans_le (le_max_right _ _), hβ, ?_⟩
  intro θ hθ N s hs hsN i z hz q
  apply km4_hit_rescale P hc hβ hK hz
  intro hB
  let E := km4NativeHitEvent g.1 θ N s (z / K)
  have hpres := IsIIDWeights.measurePreserving_translate _hP (vtx 0 i)
  obtain ⟨_, hfull, _, hprofile⟩ := km4_flat_profile_domain F P _hU _hP g _hg θ hθ N
  refine (measure_mono_ae (t := translate (vtx 0 i) ⁻¹' E) ?_).trans
    ((hpres.measure_preimage_le E).trans
      (hhit θ hθ N N.pos s (by exact_mod_cast hs) (by exact_mod_cast hsN) _ hB))
  filter_upwards [hfull] with w hw
  rintro ⟨j, π, hstrip, hmin, x, hx, hcol, hlarge⟩
  have hend : vtx (N : ℕ) j - vtx 0 i = vtx (N : ℕ) (j - i) :=
    Prod.ext (sub_zero _) rfl
  have hzero : (0 : Vertex 1) = vtx 0 0 := rfl
  let π₀ : (latticeGraph 1).Walk (vtx 0 0) (vtx (N : ℕ) (j - i)) :=
    (km4CenterWalk π).copy hzero hend
  have hstrip' : IsStripWalk 0 (N : ℕ) π := by
    rw [corStripEdges_zero] at hstrip
    exact hstrip
  have hstrip₀ : IsStripWalk 0 (N : ℕ) π₀ := by
    intro d hd
    dsimp only [π₀] at hd
    rw [Walk.darts_copy] at hd
    exact km4_isStripWalk_centerWalk rfl hstrip' d hd
  have hexit : corLinearExit 0 (N : ℕ) q 0 (translate (vtx 0 i) w) =
      corLinearExit 0 (N : ℕ) q i w := by
    simpa only [corVtx, zero_mul, sub_zero, zero_add] using corLinearExit_translate_height 0 (N : ℕ) i q 0 w
  let p := tiltedStripProfile N q i ⟨w, hw i⟩
  have hp : (p : EReal) = corLinearExit 0 (N : ℕ) q 0 (translate (vtx 0 i) w) :=
    (hprofile ⟨w, hw⟩ i).trans hexit.symm
  have hmin₀ : (walkCost (translate (vtx 0 i) w) π₀ : EReal) -
      ((q * ((j - i : ℤ) : ℝ) : ℝ) : EReal) =
        corLinearExit 0 (N : ℕ) q 0 (translate (vtx 0 i) w) := by
    dsimp only [π₀]
    rw [walkCost_copy, km4_walkCost_centerWalk, Int.cast_sub, hexit]
    exact hmin
  have hcol₀ : (x - vtx 0 i).1 = s := (sub_zero x.1).trans hcol
  refine ⟨j - i, π₀, Or.inl ⟨hstrip₀, ?_⟩, x - vtx 0 i, ?_, ?_⟩
  · exact km4_tilted_min_reduced g.1 θ q N N.pos (j - i) _ π₀ p hp hmin₀
  · dsimp only [π₀]
    rw [Walk.support_copy]
    exact km4_sub_mem_centerWalk π hx
  · exact km4_hit_centered_visit hsN (zero_le_one.trans hB) (div_mul_cancel₀ z hK.ne')
      ((hscale θ hθ).2.2 s (by exact_mod_cast hs)).2.2.2 hcol₀ hlarge

end FPPFluctuations.Landscape.Lattice
