module

public import FPPFluctuations.Landscape.Main.Lattice.Length.Domain
import FPPFluctuations.Landscape.Main.Lattice.Cut.Comparison
import FPPFluctuations.Lattice.StripCompare.Crossing
import FPPFluctuations.Lattice.CorChart.PassageTime
import FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Probability.Independence.InfinitePi

/-! Extend a shorter crossing or end its prefix at the first visit to the cut
column, as in landscape.tex line 856. -/

public section

open MeasureTheory ProbabilityTheory CurvatureVariance FPPLattice FPPCurvature SimpleGraph
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal

namespace FPPFluctuations.Landscape.Lattice

/-- Translation of the configuration preserves the product law of the weights. -/
theorem km4_length_translate_preserving
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (a : Vertex 1) :
    MeasurePreserving (translate a) P P := by
  have hprod : P = Measure.infinitePi (fun _ : Edge 1 => F) := by
    simpa only [Measure.map_id', (hP.2 _).map_eq] using
      hP.1.map_fun_eq_infinitePi_map (fun e => measurable_pi_apply e)
  refine ⟨measurable_translate a, ?_⟩
  rw [hprod]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Edge 1 => F) ((CurvatureVariance.Infra.Percolation.latticeShift a).mapEdgeSet.injective)

theorem km4_length_tiltedStripCost (N : ℕ+) (q : ℝ) (i j : ℤ) (w : Config 1) :
    tiltedStripCost N q i j w =
      (stripTime 0 (N : ℕ) w (vtx 0 i) (vtx (N : ℕ) j) : EReal) +
        ((-(q * ((j : ℝ) - i)) : ℝ) : EReal) := by
  simp only [tiltedStripCost, stripCost, corVtx, zero_mul, neg_zero, add_zero, corTime_zero_chart,
    sub_eq_add_neg, EReal.coe_neg]

private theorem length_profile_le_walk (N : ℕ+) (q : ℝ) (i j : ℤ) (w : flatProfileLocus N q)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx (N : ℕ) j)) (hp : IsStripWalk 0 (N : ℕ) p) :
    flatProfilePath N q w i ≤ (walkCost w.1 p : ℝ) - q * ((j : ℝ) - i) := by
  have hc := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ w.1 p hp)
  have hval : (flatProfilePath N q w i : EReal) = corLinearExit 0 (N : ℕ) q i w.1 := by
    change (linInterp (fun j => tiltedStripProfile N q j ⟨w.1, w.2 j⟩) i : EReal) = _
    rw [linInterp_intCast]
    exact km4_tiltedStripProfile_eq_corLinearExit N q i ⟨w.1, w.2 i⟩
  apply EReal.coe_le_coe_iff.mp
  rw [hval, ← km4_iInf_tiltedStripCost_eq_corLinearExit, EReal.coe_sub]
  refine (iInf_le _ j).trans ?_
  rw [km4_length_tiltedStripCost, EReal.coe_neg, ← EReal.coe_nnreal_eq_coe_real]
  exact add_le_add_left hc _

theorem km4_length_optimal_walk (N : ℕ+) (q : ℝ) (i : ℤ) (w : flatProfileLocus N q) :
    ∃ (j : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx (N : ℕ) j)),
      IsStripWalk 0 (N : ℕ) p ∧
      (walkCost w.1 p : EReal) - ((q * ((j : ℝ) - i) : ℝ) : EReal) =
        corLinearExit 0 (N : ℕ) q i w.1 ∧
      flatProfilePath N q w i = (walkCost w.1 p : ℝ) - q * ((j : ℝ) - i) := by
  obtain ⟨j, p, a, hp, hc, ha, hmin⟩ := w.2 i
  have hopt : corLinearExit 0 (N : ℕ) q i w.1 = tiltedStripCost N q i j w.1 := by
    rw [← km4_iInf_tiltedStripCost_eq_corLinearExit]
    exact le_antisymm (iInf_le _ j) (ha ▸ le_iInf hmin)
  have heq : (walkCost w.1 p : EReal) - ((q * ((j : ℝ) - i) : ℝ) : EReal) =
      corLinearExit 0 (N : ℕ) q i w.1 := by
    rw [hopt, tiltedStripCost, ← hc]
  rw [corStripEdges_zero] at hp
  refine ⟨j, p, hp, heq, ?_⟩
  rw [km4_length_profile_node, ← heq, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
    EReal.toReal_coe]

theorem km4_length_upper_crossing (s d : ℕ+) (q : ℝ) (i y : ℤ)
    (w : flatProfilePairLocus s (s + d) q)
    (hterminal : tiltedStripCost s q i y w.1 = corLinearExit 0 (s : ℕ) q i w.1)
    (hshift : translate (vtx (s : ℕ) 0) w.1 ∈ flatProfileLocus d q) :
    flatProfilePath (s + d) q ⟨w.1, w.2.2⟩ i ≤
      flatProfilePath s q ⟨w.1, w.2.1⟩ i +
        flatProfilePath d q ⟨translate (vtx (s : ℕ) 0) w.1, hshift⟩ y := by
  have hl := km4_corLinearExit_le_oneCutProfile s d q i w.1
  change corLinearExit 0 (((s + d : ℕ+) : ℕ) : ℤ) q i w.1 ≤ _ at hl
  have hr : oneCutProfile s d q i w.1 ≤ tiltedStripCost s q i y w.1 +
      corLinearExit 0 (d : ℕ) q y (translate (vtx (s : ℕ) 0) w.1) := by
    obtain ⟨j, _, _, _, _, hj, hmin⟩ := hshift y
    have hopt : corLinearExit 0 (d : ℕ) q y (translate (vtx (s : ℕ) 0) w.1) =
        tiltedStripCost d q y j (translate (vtx (s : ℕ) 0) w.1) := by
      rw [← km4_iInf_tiltedStripCost_eq_corLinearExit]
      exact le_antisymm (iInf_le _ j) (hj ▸ le_iInf hmin)
    rw [oneCutProfile, hopt]
    exact (iInf_le _ y).trans (iInf_le _ j)
  have hs := km4_tiltedStripProfile_eq_corLinearExit s q i ⟨w.1, w.2.1 i⟩
  have hd := km4_tiltedStripProfile_eq_corLinearExit d q y
    ⟨translate (vtx (s : ℕ) 0) w.1, hshift y⟩
  have hb := km4_tiltedStripProfile_eq_corLinearExit (s + d) q i ⟨w.1, w.2.2 i⟩
  have h := hl.trans hr
  rw [hterminal, ← hs, ← hd, ← hb, ← EReal.coe_add] at h
  simp only [km4_length_profile_node, ← hs, ← hd, ← hb, EReal.toReal_coe]
  exact EReal.coe_le_coe_iff.mp h

private theorem length_first_hit {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {s : ℤ} (hu : u.1 < s) (hv : s ≤ v.1) :
    ∃ k : ℕ, k ≤ p.length ∧ (p.getVert k).1 = s ∧
      ∀ l < k, (p.getVert l).1 < s := by
  let col (l : ℕ) := (p.getVert l).1
  have hhit : ∃ k, s ≤ col k := ⟨p.length, by simpa [col] using hv⟩
  let k := Nat.find hhit
  have hk : s ≤ col k := Nat.find_spec hhit
  have hkN : k ≤ p.length := Nat.find_min' hhit (by simpa [col] using hv)
  have hprev (l : ℕ) (hl : l < k) : col l < s := lt_of_not_ge (Nat.find_min hhit hl)
  have hk₀ : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    rw [he, show col 0 = u.1 by simp [col]] at hk
    exact hu.not_ge hk
  have ha := p.adj_getVert_succ (i := k - 1) (by omega)
  have hstep := stripCompare_abs_fst_le_norm (point (p.getVert (k - 1 + 1)) -
    point (p.getVert (k - 1)))
  rw [norm_sub_rev, norm_point_sub_point_of_adj ha] at hstep
  change |((col (k - 1 + 1) : ℤ) : ℝ) - ((col (k - 1) : ℤ) : ℝ)| ≤ 1 at hstep
  have hstep' : |col (k - 1 + 1) - col (k - 1)| ≤ 1 := by exact_mod_cast hstep
  rw [show k - 1 + 1 = k by omega] at hstep'
  have := (abs_le.mp hstep').2
  have := hprev (k - 1) (by omega)
  exact ⟨k, hkN, by change col k = s; omega, hprev⟩

private theorem length_take_strip {u v : Vertex 1} {s S : ℤ} {k : ℕ}
    (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk 0 S p)
    (hk : k ≤ p.length) (hcut : (p.getVert k).1 = s)
    (hprev : ∀ l < k, (p.getVert l).1 < s) : IsStripWalk 0 s (p.take k) := by
  intro d hd
  rw [Walk.darts_take] at hd
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hd
  have hlk : l < k := (by simpa only [List.length_take] using hl :
    l < min k p.darts.length).trans_le (min_le_left _ _)
  have hlp : l < p.darts.length := by rw [Walk.length_darts]; omega
  have hmem := hp (getElem p.darts l hlp) (List.getElem_mem hlp)
  rw [List.getElem_take]
  rw [Walk.darts_getElem_eq_getVert] at hmem ⊢
  have hleft := hprev l hlk
  have hright : (p.getVert (l + 1)).1 ≤ s := by
    rcases (show l + 1 ≤ k by omega).eq_or_lt with he | he
    · rw [he, hcut]
    · exact (hprev _ he).le
  refine ⟨fun x hx => ⟨(hmem.1 x hx).1, ?_⟩, ?_⟩
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hleft.le
    · exact hright
  · rintro ⟨c, hc, heq⟩
    rcases Set.mem_insert_iff.mp hc with he | he
    · exact hmem.2 ⟨c, Or.inl he, heq⟩
    · exact hleft.ne ((heq _ (Sym2.mem_mk_left _ _)).trans (Set.mem_singleton_iff.mp he))

theorem km4_length_lower_crossing (s S : ℕ+) (hs : s ≤ S) (q : ℝ) (i : ℤ)
    (w : flatProfilePairLocus s S q) :
    ∃ (j : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx (S : ℕ) j)) (x : Vertex 1)
      (r : (latticeGraph 1).Walk x (vtx (S : ℕ) j)),
      IsStripWalk 0 (S : ℕ) p ∧
      (walkCost w.1 p : EReal) - ((q * ((j : ℝ) - i) : ℝ) : EReal) =
        corLinearExit 0 (S : ℕ) q i w.1 ∧
      x ∈ p.support ∧ x.1 = (s : ℕ) ∧
      flatProfilePath S q ⟨w.1, w.2.2⟩ i - flatProfilePath s q ⟨w.1, w.2.1⟩ i ≥
        (walkCost w.1 r : ℝ) - q * ((j : ℝ) - x.2 0) := by
  obtain ⟨j, p, hp, heq, hlong⟩ := km4_length_optimal_walk S q i ⟨w.1, w.2.2⟩
  have hs₀ : (0 : ℤ) < (s : ℕ) := by exact_mod_cast s.pos
  have hs' : ((s : ℕ) : ℤ) ≤ (S : ℕ) := by exact_mod_cast hs
  obtain ⟨k, hk, hcut, hprev⟩ := length_first_hit p hs₀ hs'
  let x := p.getVert k
  have hx : x = vtx (s : ℕ) (x.2 0) :=
    Prod.ext hcut (funext fun l => by rw [Subsingleton.elim l 0]; rfl)
  let pref := (p.take k).copy rfl hx
  have hpref : IsStripWalk 0 (s : ℕ) pref := by
    intro e he
    exact length_take_strip p hp hk hcut hprev e (by simpa only [pref, Walk.darts_copy] using he)
  have hshort := length_profile_le_walk s q i (x.2 0) ⟨w.1, w.2.1⟩ pref hpref
  have hcopy : walkCost w.1 pref = walkCost w.1 (p.take k) := by
    simp only [pref, walkCost, Walk.darts_copy]
  have hcost : (walkCost w.1 p : ℝ) =
      (walkCost w.1 pref : ℝ) + (walkCost w.1 (p.drop k) : ℝ) := by
    conv_lhs => rw [← p.append_take_drop_eq k]
    simp only [walkCost_append, NNReal.coe_add, hcopy]
  refine ⟨j, p, x, p.drop k, hp, heq, p.getVert_mem_support k, hcut, ?_⟩
  rw [hlong, hcost]
  linarith only [hshort]

end FPPFluctuations.Landscape.Lattice
