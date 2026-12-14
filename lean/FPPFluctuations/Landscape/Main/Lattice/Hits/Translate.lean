module

public import FPPFluctuations.Curvature.Profile.Defs.Basic
public import FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Landscape.Main.Lattice.Chart.Coordinates
public import CurvatureVariance.Infra.FPP.Translation
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import FPPFluctuations.Curvature.Profile.Root.Finw08
import CurvatureVariance.Infra.Geodesics.Basic

/-! Walk translation and tail rescaling for the exact-column estimates (ls:814–815). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance FPPLattice FPPCurvature SimpleGraph
open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Geodesics (walkCost_copy)
open CurvatureVariance.Infra.Percolation (latticeShift)
open scoped NNReal ENNReal

/-- Subtract the starting vertex from every vertex of a walk. -/
def km4CenterWalk {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
    (latticeGraph 1).Walk 0 (v - u) :=
  (π.map (latticeShift (-u)).toHom).copy
    (show (latticeShift (-u)).toHom u = 0 from add_neg_cancel u)
    (show (latticeShift (-u)).toHom v = v - u from (sub_eq_add_neg v u).symm)

theorem km4_sub_mem_centerWalk {u v x : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (hx : x ∈ π.support) : x - u ∈ (km4CenterWalk π).support := by
  rw [km4CenterWalk, Walk.support_copy, Walk.support_map]
  exact List.mem_map.mpr ⟨x, hx, (sub_eq_add_neg x u).symm⟩

theorem km4_walkCost_centerWalk {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (w : Config 1) : walkCost (translate u w) (km4CenterWalk π) = walkCost w π := by
  rw [km4CenterWalk, walkCost_copy, walkCost_map_latticeShift, translate_translate,
    neg_add_cancel, translate_zero]

private theorem km4_strip_edge_vertical_shift (a b : ℤ) (u : Vertex 1) (hu : u.1 = 0)
    (e : Edge 1) (he : e ∈ stripEdgeSet a b) :
    (latticeShift u).mapEdgeSet e ∈ stripEdgeSet a b := by
  change _ ∧ ¬ _ at he ⊢
  simp only [coe_latticeShift_mapEdgeSet, Sym2.mem_map]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [Prod.fst_add, hu, add_zero] using he.1 x hx
  · rintro ⟨c, hc, h⟩
    apply he.2
    refine ⟨c, hc, fun x hx => ?_⟩
    simpa only [Prod.fst_add, hu, add_zero] using h (x + u) ⟨x, hx, rfl⟩

theorem km4_isStripWalk_centerWalk {a b : ℤ} {u v : Vertex 1} (hu : u.1 = 0)
    {π : (latticeGraph 1).Walk u v} (hπ : IsStripWalk a b π) :
    IsStripWalk a b (km4CenterWalk π) := by
  intro d hd
  rw [km4CenterWalk, Walk.darts_copy, Walk.darts_map, List.mem_map] at hd
  obtain ⟨e, he, rfl⟩ := hd
  exact km4_strip_edge_vertical_shift a b (-u) (by simp only [Prod.fst_neg, hu, neg_zero])
    ⟨e.edge, e.edge_mem⟩ (hπ e he)

/-- The native planar event in Proposition 19.3, retaining all three minimizing-walk classes. -/
def km4NativeHitEvent (g : PtNorm 1) (θ : ℝ) (N : ℕ) (s B : ℝ) : Set (Config 1) :=
  {w | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
    ((IsStripWalk 0 N π ∧ (walkCost w π : ℝ) -
        tangentLine g θ (deriv (slopeCost g) θ) (vtx N j) =
        (regFlat g θ (deriv (slopeCost g) θ) 0 N 0 w).toReal) ∨
      (2 ≤ N ∧ j = round ((N : ℝ) * θ) ∧ IsStripWalk 0 N π ∧
        ((walkCost w π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N w (vtx 0 0) (vtx N j)) ∨
      (j = round ((N : ℝ) * θ) ∧ walkCost w π = passageTime w (vtx 0 0) (vtx N j))) ∧
    ∃ x ∈ π.support, s ≤ x.1 ∧ (x.1 : ℝ) ≤ min (2 * s) N ∧
      B * scaleW g s θ < |lineOffset θ 0 x|}

theorem km4_native_hit_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (g : PtNorm 1) (hg : IsTimeConstant P g) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ θ : ℝ, |θ| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N → ∀ s : ℝ, 1 ≤ s → s ≤ N →
        ∀ B : ℝ, 1 ≤ B → P (km4NativeHitEvent g θ N s B) ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ β))) :=
  profile_hits_of_useful F hU P hP g hg

theorem km4_hit_centered_visit {g : PtNorm 1} {θ B K z : ℝ} {N s : ℕ}
    (hs : s ≤ N) (hB : 0 ≤ B) (hBK : B * K = z)
    (hscale : scaleW g s θ ≤ K * (s : ℝ) ^ ((2 : ℝ) / 3))
    {x : Vertex 1} (hx : x.1 = s)
    (hlarge : z * (s : ℝ) ^ ((2 : ℝ) / 3) < |transverseOffset θ x|) :
    (s : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ min (2 * (s : ℝ)) N ∧
      B * scaleW g s θ < |lineOffset θ 0 x| := by
  rw [hx, Int.cast_natCast]
  refine ⟨le_rfl, le_min (by linarith only [Nat.cast_nonneg (α := ℝ) s]) (by exact_mod_cast hs), ?_⟩
  have hoffset : lineOffset θ 0 x = transverseOffset θ x := by
    rw [lineOffset, transverseOffset, sub_zero]
  rw [hoffset]
  apply lt_of_le_of_lt _ hlarge
  calc
    B * scaleW g s θ ≤ B * (K * (s : ℝ) ^ ((2 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hscale hB
    _ = z * (s : ℝ) ^ ((2 : ℝ) / 3) := by rw [← mul_assoc, hBK]

/-- Rescale the threshold and absorb the range where the rescaled threshold is below one. -/
theorem km4_hit_rescale (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {c C β K z : ℝ} (hc : 0 < c) (hβ : 0 < β) (hK : 0 < K) (hz : 1 ≤ z)
    (A : Set (Config 1))
    (hbound : 1 ≤ z / K → P A ≤ ENNReal.ofReal (C * Real.exp (-(c * (z / K) ^ β)))) :
    P A ≤ ENNReal.ofReal (max C (Real.exp c) * Real.exp (-((c / K ^ β) * z ^ β))) := by
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have heq : c * (z / K) ^ β = (c / K ^ β) * z ^ β := by
    rw [Real.div_rpow hz₀ hK.le, ← mul_div_assoc, div_mul_eq_mul_div, mul_comm c]
  rw [← heq]
  by_cases h : 1 ≤ z / K
  · exact (hbound h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · have hr : (z / K) ^ β ≤ 1 := Real.rpow_le_one (div_nonneg hz₀ hK.le)
      (le_of_not_ge h) hβ.le
    have hexp : Real.exp (-c) ≤ Real.exp (-(c * (z / K) ^ β)) :=
      Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hr hc.le])
    calc
      P A ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (Real.exp c * Real.exp (-c)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul (le_max_right _ _) hexp (Real.exp_pos _).le
          ((Real.exp_pos _).le.trans (le_max_right _ _)))

end FPPFluctuations.Landscape.Lattice
