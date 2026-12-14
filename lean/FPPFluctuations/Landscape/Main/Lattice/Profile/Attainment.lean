module

public import FPPFluctuations.Frozen.Landscape.Defs.HasTiltedStripMinimum
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Curvature.Lower.Angle.Finw08
import FPPFluctuations.Curvature.Profile.Rough.Crossings
import FPPFluctuations.Curvature.Brownian.Defs.Response
import FPPFluctuations.Curvature.Profile.Root.AngularGeometry
import FPPFluctuations.Lattice.CorChart.PassageTime
import FPPFluctuations.Lattice.Strip.PassageTime
import FPPFluctuations.Lattice.IntCells.Geometry
import Mathlib.Tactic.Ring

/-! Real attainment of the tilted strip minima, with a direct proof for unit strips
(landscape.tex lines 783–787 and planar.tex lines 293–305, 317–325). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open SimpleGraph CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

private theorem profile_zero_strip_cost (N : ℕ+) (w : Config 1) (i j : ℤ) :
    stripCost 0 (N : ℕ) w i j = stripTime 0 (N : ℕ) w (vtx 0 i) (vtx (N : ℕ) j) := by
  simp only [stripCost, corTime_zero_chart, corVtx, zero_mul, sub_zero]

private theorem profile_unit_dart (d : (latticeGraph 1).Dart)
    (hd : (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet 0 1) :
    d.fst.1 ≠ d.snd.1 ∧ d.fst.2 = d.snd.2 ∧ 0 ≤ d.snd.1 ∧ d.snd.1 ≤ 1 := by
  have hf := hd.1 _ (Sym2.mem_mk_left d.fst d.snd)
  have hs := hd.1 _ (Sym2.mem_mk_right d.fst d.snd)
  have hne : d.fst.1 ≠ d.snd.1 := by
    intro heq
    apply hd.2
    refine ⟨d.fst.1, ?_, fun x hx => ?_⟩
    · change d.fst.1 = 0 ∨ d.fst.1 = 1
      omega
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · rfl
      · exact heq.symm
  refine ⟨hne, ?_, hs⟩
  rcases latticeGraph_adj.mp d.adj with hadd | hsub | ⟨k, h | h⟩
  · rw [hadd]
    exact (add_zero _).symm
  · rw [hsub]
    exact (sub_zero _).symm
  · exact (hne (by simpa only [Prod.fst_add, add_zero] using
      (congrArg Prod.fst h).symm)).elim
  · exact (hne (by simpa only [Prod.fst_sub, sub_zero] using
      (congrArg Prod.fst h).symm)).elim

private theorem profile_unit_walk_height {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (hγ : IsStripWalk 0 1 γ) : u.2 = v.2 := by
  induction γ with
  | nil => rfl
  | @cons u x v h γ ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, x), h⟩
    exact (profile_unit_dart d (hγ d (List.mem_cons_self ..))).2.1.trans
      (ih fun e he => hγ e (List.mem_cons_of_mem _ he))

private theorem profile_unit_walk_lower (w : Config 1) (i : ℤ) {v : Vertex 1}
    (hv : v.1 = 1) (γ : (latticeGraph 1).Walk (vtx 0 i) v) (hγ : IsStripWalk 0 1 γ)
    (h : (latticeGraph 1).Adj (vtx 0 i) (vtx 1 i)) :
    w ⟨s(vtx 0 i, vtx 1 i), h⟩ ≤ walkCost w γ := by
  cases γ with
  | nil =>
    change (0 : ℤ) = 1 at hv
    omega
  | @cons _ x _ hx γ =>
    let d : (latticeGraph 1).Dart := ⟨(vtx 0 i, x), hx⟩
    obtain ⟨hne, hh, hlo, hhi⟩ := profile_unit_dart d (hγ d (List.mem_cons_self ..))
    have hcol : x.1 = 1 := by
      change 0 ≠ x.1 at hne
      change 0 ≤ x.1 at hlo
      change x.1 ≤ 1 at hhi
      omega
    have hex : x = vtx 1 i := Prod.ext hcol hh.symm
    subst x
    rw [walkCost_cons]
    exact le_add_of_nonneg_right zero_le

/-- Every configuration has an attained tilted minimum in a unit strip. -/
theorem km4_has_tilted_strip_minimum_one (q : ℝ) (i : ℤ) (w : Config 1) :
    has_tilted_strip_minimum 1 q i w := by
  have h : (latticeGraph 1).Adj (vtx 0 i) (vtx 1 i) :=
    latticeGraph_adj.mpr (Or.inl (Prod.ext rfl (add_zero _).symm))
  let γ : (latticeGraph 1).Walk (vtx 0 i) (vtx 1 i) := Walk.cons h Walk.nil
  have hγ : IsStripWalk 0 1 γ := by
    intro d hd
    change d ∈ [⟨(vtx 0 i, vtx 1 i), h⟩] at hd
    rw [List.mem_singleton] at hd
    subst d
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · rintro ⟨c, _, hc⟩
      have h0 := hc _ (Sym2.mem_mk_left (vtx 0 i) (vtx 1 i))
      have h1 := hc _ (Sym2.mem_mk_right (vtx 0 i) (vtx 1 i))
      change 0 = c at h0
      change 1 = c at h1
      omega
  have hcost : (walkCost w γ : ℝ≥0∞) = stripCost 0 (1 : ℤ) w i i := by
    rw [show stripCost 0 (1 : ℤ) w i i = stripTime 0 1 w (vtx 0 i) (vtx 1 i) from
      profile_zero_strip_cost 1 w i i]
    refine le_antisymm (le_iInf₂ fun π hπ => ?_) (stripTime_le_walkCost 0 1 w γ hγ)
    apply ENNReal.coe_le_coe.mpr
    simpa [γ, walkCost_cons, walkCost] using profile_unit_walk_lower w i rfl π hπ h
  have heq : tiltedStripCost 1 q i i w = ((walkCost w γ : ℝ) : EReal) := by
    change (stripCost 0 1 w i i : EReal) - ((q * ((i : ℝ) - i) : ℝ) : EReal) = _
    simp only [← hcost, sub_self, mul_zero, EReal.coe_zero, sub_zero,
      EReal.coe_nnreal_eq_coe_real]
  refine ⟨i, γ, walkCost w γ, ?_, hcost, heq, fun j => ?_⟩
  · rw [corStripEdges_zero]
    exact hγ
  · by_cases hj : j = i
    · subst j
      exact heq.ge
    have htop : stripCost 0 (1 : ℤ) w i j = ⊤ := by
      rw [show stripCost 0 (1 : ℤ) w i j = stripTime 0 1 w (vtx 0 i) (vtx 1 j) from
        profile_zero_strip_cost 1 w i j]
      refine top_unique (le_iInf₂ fun π hπ => ?_)
      exact (hj (congrFun (profile_unit_walk_height π hπ) 0).symm).elim
    change _ ≤ (stripCost 0 1 w i j : EReal) - ((q * ((j : ℝ) - i) : ℝ) : EReal)
    simp only [htop, EReal.coe_ennreal_top, EReal.top_sub_coe, le_top]

private theorem profile_tangent_charge (μ : PtNorm 1) (v q : ℝ) (N : ℕ+) (i j : ℤ) :
    tangentLine μ v q (vtx (N : ℕ) j - vtx 0 i) =
      (N : ℕ) * (slopeCost μ v - q * v) + q * ((j : ℝ) - i) := by
  change slopeCost μ v * (↑((N : ℤ) - 0) : ℝ) +
    q * ((↑(j - i) : ℝ) - v * (↑((N : ℤ) - 0) : ℝ)) = _
  simp only [sub_zero, Int.cast_natCast, Int.cast_sub]
  ring

/-- On a bounded slope chart the tilted flat minimum is attained almost surely at each start. -/
theorem km4_ae_has_tilted_strip_minimum
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (v : ℝ) (hv : |v| ≤ 5 / 4) (N : ℕ+) (i : ℤ) :
    ∀ᵐ w ∂P, has_tilted_strip_minimum N (deriv (slopeCost μ) v) i w := by
  by_cases hN : 2 ≤ (N : ℕ)
  · let q := deriv (slopeCost μ) v
    obtain ⟨κ, hκ, hgap⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
    filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ v q κ hκ (hgap v hv) N hN i]
      with w hw
    obtain ⟨hbot, htop, j, γ, hγ, hmin⟩ := hw
    let a : ℝ := (walkCost w γ : ℝ) - q * ((j : ℝ) - i)
    have hval : corLinearExit 0 (N : ℕ) q i w = (a : EReal) := by
      rw [corLinearExit_eq_regFlat_add μ v q (N : ℕ) N.pos i w,
        ← EReal.coe_toReal htop.ne hbot.ne', ← hmin, ← EReal.coe_add]
      congr 1
      unfold reducedCost a
      rw [profile_tangent_charge]
      ring
    have hexit : corLinearExit 0 (N : ℕ) q i w = ⨅ l : ℤ, tiltedStripCost N q i l w := by
      simp only [corLinearExit, corExit, tiltedStripCost, stripCost, EReal.coe_neg, sub_eq_add_neg]
    have hle (l : ℤ) : (a : EReal) ≤ tiltedStripCost N q i l w := by
      rw [← hval, hexit]
      exact iInf_le _ l
    have hcost_le : stripCost 0 (N : ℕ) w i j ≤ (walkCost w γ : ℝ≥0∞) := by
      rw [profile_zero_strip_cost]
      exact stripTime_le_walkCost 0 (N : ℕ) w γ hγ
    have hcost_ge : (walkCost w γ : ℝ≥0∞) ≤ stripCost 0 (N : ℕ) w i j := by
      apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
      apply (EReal.addLECancellable_coe (-(q * ((j : ℝ) - i)))).add_le_add_iff_right.mp
      simpa only [a, EReal.coe_sub, EReal.coe_nnreal_eq_coe_real, EReal.coe_neg, ← sub_eq_add_neg,
        tiltedStripCost] using hle j
    have hcost := le_antisymm hcost_ge hcost_le
    refine ⟨j, γ, a, ?_, hcost, ?_, hle⟩
    · rw [corStripEdges_zero]
      exact hγ
    · change tiltedStripCost N q i j w = (a : EReal)
      simp only [tiltedStripCost, ← hcost, EReal.coe_nnreal_eq_coe_real, a, EReal.coe_sub]
  · have heq : N = 1 := by
      apply PNat.eq
      have hp := N.pos
      change (N : ℕ) = 1
      omega
    rw [heq]
    exact Filter.Eventually.of_forall (km4_has_tilted_strip_minimum_one _ i)

end FPPFluctuations.Landscape.Lattice
