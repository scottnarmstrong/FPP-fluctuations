module

public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Hits.Translate
import FPPFluctuations.Landscape.Main.Lattice.Chart.Scales
import CurvatureVariance.Infra.FPP.Model
import CurvatureVariance.Infra.Geodesics.Basic

/-! The free geodesic tail at a prescribed column, at the exact chord slope (ls:814–815). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance FPPLattice FPPCurvature Set SimpleGraph
open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Geodesics (walkCost_copy)
open scoped ENNReal NNReal

theorem km4_geodesic_hit
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : PtNorm 1) (_hg : IsTimeConstant P g) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ u v : Vertex 1, ∀ s : ℕ, 1 ≤ s → (s : ℤ) ≤ (v - u).1 →
        let θ := ((v - u).2 0 : ℝ) / (v - u).1
        |θ| ≤ 5 / 4 → ∀ z : ℝ, 1 ≤ z →
        P {w | ∃ (π : (latticeGraph 1).Walk u v), walkCost w π = passageTime w u v ∧
          ∃ x ∈ π.support, x.1 = u.1 + s ∧
            z * s ^ ((2 : ℝ) / 3) < |transverseOffset θ (x - u)|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  obtain ⟨c, C, β, hc, _hC, hβ, hhit⟩ := km4_native_hit_bound F _hU P _hP g _hg
  obtain ⟨_, K, _, hK, hscale⟩ := (km4_chart_bounds F P _hU _hP g _hg).2
    (5 / 4) (by norm_num)
  refine ⟨c / K ^ β, max C (Real.exp c), β, by positivity,
    (Real.exp_pos _).trans_le (le_max_right _ _), hβ, ?_⟩
  intro u v s hs hsv θ hθ z hz
  let N := (v - u).1.toNat
  let j := (v - u).2 0
  have hN : (N : ℤ) = (v - u).1 := Int.toNat_of_nonneg (by omega)
  have hsN : s ≤ N := by omega
  have hNr : (N : ℝ) = ((v - u).1 : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hj : j = round ((N : ℝ) * θ) := by
    have hprod : (N : ℝ) * θ = (j : ℝ) := by
      change (N : ℝ) * ((j : ℝ) / ((v - u).1 : ℝ)) = _
      rw [← hNr]
      field_simp
    rw [hprod, round_intCast]
  have hend : v - u = vtx N j := by
    apply Prod.ext hN.symm
    funext k
    exact congrArg (v - u).2 (Subsingleton.elim k 0)
  apply km4_hit_rescale P hc hβ hK hz
  intro hB
  let E := km4NativeHitEvent g θ N s (z / K)
  have hpres := IsIIDWeights.measurePreserving_translate _hP u
  refine (measure_mono (t := translate u ⁻¹' E) ?_).trans
    ((hpres.measure_preimage_le E).trans
      (hhit θ hθ N (hs.trans hsN) s (by exact_mod_cast hs) (by exact_mod_cast hsN) _ hB))
  rintro w ⟨π, hmin, x, hx, hcol, hlarge⟩
  have hcol' : (x - u).1 = s := by
    change x.1 - u.1 = (s : ℤ)
    omega
  have hcost : walkCost (translate u w) (km4CenterWalk π) = passageTime (translate u w) 0 (v - u) := by
    rw [km4_walkCost_centerWalk, passageTime_translate, zero_add, sub_add_cancel]
    exact hmin
  have hzero : (0 : Vertex 1) = vtx 0 0 := rfl
  let π₀ : (latticeGraph 1).Walk (vtx 0 0) (vtx N j) :=
    (km4CenterWalk π).copy hzero hend
  refine ⟨j, π₀, Or.inr (Or.inr ⟨hj, ?_⟩), x - u, ?_, ?_⟩
  · dsimp only [π₀]
    rw [walkCost_copy, ← hend, ← hzero]
    exact hcost
  · dsimp only [π₀]
    rw [Walk.support_copy]
    exact km4_sub_mem_centerWalk π hx
  · exact km4_hit_centered_visit hsN (zero_le_one.trans hB) (div_mul_cancel₀ z hK.ne')
      ((hscale θ hθ).2.2 s (by exact_mod_cast hs)).2.2.2 hcol' hlarge

end FPPFluctuations.Landscape.Lattice
