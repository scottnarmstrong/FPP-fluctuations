module

public import FPPFluctuations.Landscape.Main.Lattice.Cut.Profile
public import FPPFluctuations.Curvature.Brownian.Defs.Response
import FPPFluctuations.Curvature.Brownian.Match.Geometry
import FPPFluctuations.Curvature.Brownian.Join.Comparison
import FPPFluctuations.Curvature.Found.Layers.Fields
import FPPFluctuations.Curvature.Found.Layers.Walks
import FPPFluctuations.Lattice.CorChart.PassageTime
import FPPFluctuations.Lattice.Strip.PassageTime
import FPPFluctuations.Lattice.Strip.Geometry
import CurvatureVariance.Infra.FPP.Lattice
import CurvatureVariance.Infra.FPP.Walks

/-! Inclusion of ordinary, one-cut and layered crossings on the same configuration. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance FPPLattice FPPCurvature SimpleGraph
open CurvatureVariance.Infra.FPP (translate latticeGraph_adj walkCost_append)
open scoped ENNReal NNReal

private theorem cut_tiltedStripCost_eq (r : ℕ+) (q : ℝ) (i j : ℤ) (w : Config 1) :
    tiltedStripCost r q i j w =
      (stripTime 0 (r : ℕ) w (vtx 0 i) (vtx (r : ℕ) j) : EReal) +
        ((-(q * ((j : ℝ) - i)) : ℝ) : EReal) := by
  simp only [tiltedStripCost, stripCost, corVtx, zero_mul, neg_zero, add_zero, corTime_zero_chart,
    sub_eq_add_neg, EReal.coe_neg]

private theorem cut_add_tilted (a b : ℝ≥0∞) (q : ℝ) (i y j : ℤ) :
    ((a : EReal) + ((-(q * ((y : ℝ) - i)) : ℝ) : EReal)) +
      ((b : EReal) + ((-(q * ((j : ℝ) - y)) : ℝ) : EReal)) =
      ((a + b : ℝ≥0∞) : EReal) + ((-(q * ((j : ℝ) - i)) : ℝ) : EReal) := by
  rw [add_add_add_comm, ← EReal.coe_ennreal_add, ← EReal.coe_add]
  congr 2
  ring

private theorem cut_stripTime_le_sum (r N : ℕ) (w : Config 1) (i y j : ℤ) :
    stripTime 0 (r + N : ℕ) w (vtx 0 i) (vtx (r + N : ℕ) j) ≤
      stripTime 0 r w (vtx 0 i) (vtx r y) +
        stripTime r (r + N : ℕ) w (vtx r y) (vtx (r + N : ℕ) j) := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun p hp s hs => ?_
  have hp' : IsStripWalk 0 (r + N : ℕ) p :=
    fun d hd => stripEdgeSet_mono le_rfl (by omega) (hp d hd)
  have hs' : IsStripWalk 0 (r + N : ℕ) s :=
    fun d hd => stripEdgeSet_mono (Int.natCast_nonneg _) le_rfl (hs d hd)
  simpa only [walkCost_append, ENNReal.coe_add] using
    stripTime_le_walkCost 0 (r + N : ℕ) w (p.append s) (IsStripWalk.append hp' hs')

theorem km4_corLinearExit_le_oneCutProfile (r N : ℕ+) (q : ℝ) (i : ℤ) (w : Config 1) :
    corLinearExit 0 (((r : ℕ) + (N : ℕ) : ℕ) : ℤ) q i w ≤ oneCutProfile r N q i w := by
  rw [join_corLinearExit_eq_iInf, oneCutProfile]
  refine le_iInf fun y => le_iInf fun j => (iInf_le _ j).trans ?_
  rw [cut_tiltedStripCost_eq, cut_tiltedStripCost_eq, cut_add_tilted]
  have h := match_stripTime_translate (r : ℕ) (N : ℕ) w y j
  change stripTime 0 (N : ℕ) (translate (vtx (r : ℕ) 0) w) _ _ = _ at h
  rw [h]
  exact add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (cut_stripTime_le_sum r N w i y j)) _

private theorem cut_exists_horizontal (n : ℕ) (a i : ℤ) :
    ∃ p : (latticeGraph 1).Walk (vtx a i) (vtx (a + n) i), IsStripWalk a (a + n) p := by
  induction n generalizing a with
  | zero =>
    rw [show a + ((0 : ℕ) : ℤ) = a by omega]
    exact ⟨Walk.nil, fun _ hd => by simp at hd⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (a + 1)
    have hadj : (latticeGraph 1).Adj (vtx a i) (vtx (a + 1) i) := by
      apply latticeGraph_adj.mpr
      exact Or.inl (Prod.ext rfl (funext fun _ => (add_zero i).symm))
    have hend : a + 1 + (n : ℤ) = a + (↑(n + 1) : ℤ) := by omega
    refine ⟨(Walk.cons hadj p).copy rfl (congrArg (fun z => vtx z i) hend), ?_⟩
    intro d hd
    simp only [Walk.darts_copy, Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · change (∀ z ∈ s(vtx a i, vtx (a + 1) i), a ≤ z.1 ∧ z.1 ≤ a + (↑(n + 1) : ℤ)) ∧ _
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hz with rfl | rfl
        · change a ≤ a ∧ a ≤ a + (↑(n + 1) : ℤ)
          omega
        · change a ≤ a + 1 ∧ a + 1 ≤ a + (↑(n + 1) : ℤ)
          omega
      · rintro ⟨c, _, hc⟩
        have h₁ : a = c := hc _ (Sym2.mem_mk_left _ _)
        have h₂ : a + 1 = c := hc _ (Sym2.mem_mk_right _ _)
        omega
    · exact stripEdgeSet_mono (show a ≤ a + 1 by omega) hend.le (hp d hd)

private theorem cut_tilted_diagonal_lt_top (r : ℕ+) (q : ℝ) (i : ℤ) (w : Config 1) :
    tiltedStripCost r q i i w < ⊤ := by
  obtain ⟨p, hp⟩ := cut_exists_horizontal r 0 i
  let p' := p.copy rfl (congrArg (fun z => vtx z i) (zero_add ((r : ℕ) : ℤ)))
  have hp' : IsStripWalk 0 (r : ℕ) p' := by
    intro d hd
    exact (zero_add ((r : ℕ) : ℤ)) ▸ hp d (by simpa only [p', Walk.darts_copy] using hd)
  have hc := (stripTime_le_walkCost 0 (r : ℕ) w p' hp').trans_lt ENNReal.coe_lt_top
  rw [cut_tiltedStripCost_eq, sub_self, mul_zero, neg_zero, EReal.coe_zero, add_zero,
    ← EReal.coe_ennreal_top]
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hc

theorem km4_oneCutProfile_lt_top (r N : ℕ+) (q : ℝ) (i : ℤ) (w : Config 1) :
    oneCutProfile r N q i w < ⊤ := by
  unfold oneCutProfile
  exact ((iInf_le _ i).trans (iInf_le _ i)).trans_lt (EReal.add_lt_top
    (cut_tilted_diagonal_lt_top r q i w).ne (cut_tilted_diagonal_lt_top N q i _).ne)


private theorem cut_stripTime_le_layeredTime {L : ℕ} (hL : 1 ≤ L) (m : ℕ+)
    (w : Config 1) (i j : ℤ) :
    stripTime 0 ((m : ℕ) * L : ℕ) w (vtx 0 i) (vtx ((m : ℕ) * L : ℕ) j) ≤
      layeredTime L 0 (m : ℕ) w i j := by
  unfold layeredTime
  refine le_iInf₂ fun p hp => ?_
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg _
  have hs : IsStripWalk 0 (((m : ℕ) * L : ℕ) : ℤ) p := by
    intro d hd
    let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
    obtain ⟨hv, ha, hb⟩ := hp.1 d hd
    change 0 ≤ layerOf L e at ha
    change layerOf L e < (m : ℕ) at hb
    have he := (inLayer_iff_mem_stripEdgeSet hL (layerOf L e) e).mp ⟨hv, rfl⟩
    exact stripEdgeSet_mono (mul_nonneg ha hL₀)
      (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (by omega) hL₀) he
  simpa only [cutSite, zero_mul, Nat.cast_mul] using stripTime_le_walkCost _ _ w p hs

private theorem cut_le_tilted_iInf (f : ℤ → ℝ≥0∞) (a : EReal) (b : ℝ)
    (h : ∀ y, a ≤ (f y : EReal) + (b : EReal)) :
    a ≤ ((⨅ y, f y : ℝ≥0∞) : EReal) + (b : EReal) := by
  have ha : a - (b : EReal) ≤ ⨅ y, (f y : EReal) :=
    le_iInf fun y => EReal.sub_le_of_le_add (h y)
  have hcoe : (⨅ y, (f y : EReal)) = ((⨅ y, f y : ℝ≥0∞) : EReal) := by
    apply le_antisymm
    · have h₀ : (0 : EReal) ≤ ⨅ y, (f y : EReal) :=
        le_iInf fun y => EReal.coe_ennreal_nonneg _
      rw [← EReal.coe_toENNReal h₀, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact le_iInf fun y => by
        simpa only [EReal.toENNReal_coe] using
          EReal.toENNReal_le_toENNReal (iInf_le (fun z => (f z : EReal)) y)
    · exact le_iInf fun y => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f y)
  rw [hcoe] at ha
  simpa only [EReal.sub_add_cancel] using add_le_add_left ha (b : EReal)

theorem km4_oneCutProfile_le_layeredProfile {L : ℕ} (hL : 0 < L) (m j : ℕ+)
    (q : ℝ) (i : ℤ) (w : Config 1) :
    oneCutProfile ⟨(j : ℕ) * L, Nat.mul_pos j.2 hL⟩
        ⟨(m : ℕ) * L, Nat.mul_pos m.2 hL⟩ q i w ≤
      layeredProfile L ((m : ℕ) + (j : ℕ)) q w i := by
  rw [layeredProfile]
  refine le_iInf fun z => ?_
  have hj : (0 : ℤ) < (j : ℕ) := by exact_mod_cast j.pos
  have hjm : ((j : ℕ) : ℤ) < (((m : ℕ) + (j : ℕ) : ℕ) : ℤ) := by
    have := m.pos
    omega
  rw [layeredTime_eq_iInf_add hL hj hjm]
  apply cut_le_tilted_iInf
  intro y
  refine ((iInf_le _ y).trans (iInf_le _ z)).trans ?_
  erw [cut_tiltedStripCost_eq, cut_tiltedStripCost_eq, cut_add_tilted]
  apply add_le_add_left
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  apply add_le_add
  · exact cut_stripTime_le_layeredTime hL j w i y
  · have hs := layeredTime_translate hL 0 (m : ℕ) (j : ℕ) 0 y z w
    simp only [zero_add, add_zero, ← Nat.cast_mul] at hs
    rw [Nat.cast_add, hs]
    exact cut_stripTime_le_layeredTime hL m _ y z

end FPPFluctuations.Landscape.Lattice
