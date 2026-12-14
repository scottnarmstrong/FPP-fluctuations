module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
import FPPFluctuations.Lattice.Planar.Adjacency
import FPPFluctuations.Lattice.Strip.Geometry
import CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-! Deterministic geometry of finite lattice tubes. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance FPPLattice SimpleGraph Set
open CurvatureVariance.Infra.FPP

/-- The vertices of a tube, including its two face columns. -/
def km4TubeVertices (a b : ℤ) (f : Vertex 1 → ℝ) (x R : ℝ) : Set (Vertex 1) :=
  {v | InStrip a b v ∧ |f v - x| ≤ R}

/-- Paths admissible for the restricted strip reward. -/
def Km4TubePath (u v : Vertex 1) (f : Vertex 1 → ℝ) (x R : ℝ) :=
  {p : (latticeGraph 1).Walk u v // p.IsPath ∧ IsStripWalk u.1 v.1 p ∧
    ∀ z ∈ p.support, z ∈ km4TubeVertices u.1 v.1 f x R}

theorem km4_tube_vertices_finite (a b : ℤ) (θ : Slope) (D x R : ℝ) (hD : 0 < D) :
    (km4TubeVertices a b (fun v => ((v.2 0 : ℝ) - (θ : ℝ) * v.1) / D) x R).Finite := by
  let L : ℝ := max |(a : ℝ)| |(b : ℝ)|
  let M : ℤ := ⌈D * (|x| + R) + L⌉
  refine (((finite_Icc a b).prod (finite_Icc (-M) M)).image
    (fun p : ℤ × ℤ => vtx p.1 p.2)).subset ?_
  intro v hv
  obtain ⟨⟨ha, hb⟩, h⟩ := hv
  have hc : |(v.1 : ℝ)| ≤ L := by
    apply abs_le.mpr
    have ha' : (a : ℝ) ≤ v.1 := by exact_mod_cast ha
    have hb' : (v.1 : ℝ) ≤ b := by exact_mod_cast hb
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans ha'),
      hb'.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let z := ((v.2 0 : ℝ) - (θ : ℝ) * v.1) / D
  have hz : |z| ≤ |x| + R := by
    have hh := abs_sub_abs_le_abs_sub z x
    linarith only [hh, h]
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have hv : |(v.2 0 : ℝ)| ≤ (M : ℝ) := calc
    _ = |D * z + (θ : ℝ) * v.1| := by
      congr 1
      dsimp [z]
      field_simp
      ring
    _ ≤ D * |z| + |(θ : ℝ)| * |(v.1 : ℝ)| := by
      simpa only [abs_mul, abs_of_pos hD] using abs_add_le (D * z) ((θ : ℝ) * v.1)
    _ ≤ D * (|x| + R) + L := by
      apply add_le_add (mul_le_mul_of_nonneg_left hz hD.le)
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ).trans hc
    _ ≤ _ := Int.le_ceil _
  have hv' := abs_le.mp hv
  refine ⟨(v.1, v.2 0), ⟨⟨ha, hb⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · exact_mod_cast hv'.1
  · exact_mod_cast hv'.2
  · refine Prod.ext (show (vtx v.1 (v.2 0)).1 = v.1 from rfl) ?_
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    rfl

theorem km4_tube_path_finite (u v : Vertex 1) (f : Vertex 1 → ℝ) (x R : ℝ)
    (h : (km4TubeVertices u.1 v.1 f x R).Finite) : Finite (Km4TubePath u v f x R) := by
  classical
  let S := km4TubeVertices u.1 v.1 f x R
  let _ : Fintype S := h.fintype
  let list (p : Km4TubePath u v f x R) : List S :=
    p.val.support.attach.map (fun z => ⟨z.val, p.property.2.2 z.val z.property⟩)
  have erase (p : Km4TubePath u v f x R) : (list p).map Subtype.val = p.val.support := by
    change (List.map Subtype.val
      (p.val.support.attach.map (fun z => (⟨z.val, p.property.2.2 z.val z.property⟩ : S)))) = _
    rw [List.map_map]
    exact List.attach_map_subtype_val _
  have bounded (p : Km4TubePath u v f x R) : (list p).length ≤ Fintype.card S := by
    have hn : (list p).Nodup := by
      apply List.Nodup.of_map (f := Subtype.val)
      rw [erase]
      exact p.property.1.support_nodup
    rw [← List.toFinset_card_of_nodup hn]
    exact Finset.card_le_univ _
  let code (p : Km4TubePath u v f x R) (i : Fin (Fintype.card S)) := (list p)[i.val]?
  exact Finite.of_injective code fun p q hpq => by
    apply Subtype.ext
    apply Walk.support_injective
    rw [← erase p, ← erase q]
    congr 1
    apply List.ext_getElem?'
    intro i hi
    have hcard := hi.trans_le (max_le (bounded p) (bounded q))
    exact congrFun hpq ⟨i, hcard⟩

/-- Every vertex of a nontrivial strip walk is between the strip faces. -/
theorem km4_tube_support_in_strip {u v : Vertex 1} (huv : u.1 ≤ v.1)
    (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk u.1 v.1 p) :
    ∀ z ∈ p.support, InStrip u.1 v.1 z := by
  intro z hz
  classical
  by_cases he : z = v
  · subst z
    exact ⟨huv, le_rfl⟩
  have aux {a b : ℤ} {s t : Vertex 1} (q : (latticeGraph 1).Walk s t)
      (hq : IsStripWalk a b q) {z : Vertex 1} (hz : z ∈ q.support) (hne : z ≠ t) :
      InStrip a b z := by
    induction q with
    | nil =>
      exact (hne (by simpa only [Walk.support_nil, List.mem_singleton] using hz)).elim
    | @cons s t r hadj q ih =>
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact (hq ⟨(z, t), hadj⟩ (by rw [Walk.darts_cons]; exact List.mem_cons_self)).1
          z (Sym2.mem_mk_left _ _)
      · exact ih (fun d hd => hq d (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ hd)) hz hne
  exact aux p hp hz he

private theorem km4_tube_vertical (c i j : ℤ) :
    ∃ p : (latticeGraph 1).Walk (vtx c i) (vtx c j),
      ∀ z ∈ p.support, z.1 = c ∧ min i j ≤ z.2 0 ∧ z.2 0 ≤ max i j := by
  classical
  obtain ⟨p, hp, hc⟩ :=
    exists_transverse_walk (fun _ : Fin 1 => j) (i - j).natAbs (vtx c i) (by
      simp only [Fin.sum_univ_one, Int.natCast_natAbs, vtx])
  refine ⟨p, fun z hz => ⟨hc z hz, ?_⟩⟩
  have hsum := Nat.add_le_add (l1Dist_le_length (p.takeUntil z hz))
    (l1Dist_le_length (p.dropUntil z hz))
  rw [← Walk.length_append, p.take_spec hz] at hsum
  have hcast : ((l1Dist (vtx c i) z : ℕ) : ℤ) + (l1Dist z (vtx c j) : ℤ) ≤ p.length := by
    exact_mod_cast hsum
  rw [hp, Int.natCast_natAbs, l1Dist_eq, l1Dist_eq] at hcast
  simp only [Fin.sum_univ_one, hc z hz, vtx, sub_self, abs_zero, zero_add] at hcast
  rcases le_total i j with hij | hij
  · rw [min_eq_left hij, max_eq_right hij]
    rw [abs_of_nonpos (sub_nonpos.mpr hij)] at hcast
    constructor
    · by_contra! h
      rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)] at hcast
      omega
    · by_contra! h
      rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)] at hcast
      omega
  · rw [min_eq_right hij, max_eq_left hij]
    rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hcast
    constructor
    · by_contra! h
      rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)] at hcast
      omega
    · by_contra! h
      rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)] at hcast
      omega

private theorem km4_tube_edge_of_dart {a b : ℤ} (d : (latticeGraph 1).Dart)
    (hx : InStrip a b d.fst) (hy : InStrip a b d.snd)
    (hface : d.fst.1 ≠ d.snd.1 ∨ (a < d.fst.1 ∧ d.fst.1 < b)) :
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b := by
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy
  · rintro ⟨c, hc, heq⟩
    have hl := heq _ (Sym2.mem_mk_left d.fst d.snd)
    have hr := heq _ (Sym2.mem_mk_right d.fst d.snd)
    rcases hface with hd | hd
    · exact hd (hl.trans hr.symm)
    · rcases hc with ha | hb
      · change c = a at ha
        omega
      · change c = b at hb
        omega

private theorem km4_tube_horizontal_step {a b c h : ℤ} (ha : a ≤ c) (hb : c + 1 ≤ b) :
    ∃ p : (latticeGraph 1).Walk (vtx c h) (vtx (c + 1) h),
      IsStripWalk a b p ∧ ∀ z ∈ p.support, z = vtx c h ∨ z = vtx (c + 1) h := by
  have adj : (latticeGraph 1).Adj (vtx c h) (vtx (c + 1) h) := by
    rw [latticeGraph_adj_iff]
    change |c - (c + 1)| + |h - h| = 1
    rw [sub_self, abs_zero, add_zero, show c - (c + 1) = -1 by omega, abs_neg, abs_one]
  refine ⟨adj.toWalk, ?_, ?_⟩
  · intro d hd
    simp only [Adj.darts_toWalk, List.mem_singleton] at hd
    subst d
    exact km4_tube_edge_of_dart _ ⟨ha, show c ≤ b by omega⟩ ⟨show a ≤ c + 1 by omega, hb⟩ (Or.inl (by
      change c ≠ c + 1
      omega))
  · intro z hz
    simpa only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] using hz

private theorem km4_tube_vertical_step {a b c i j : ℤ} (ha : a < c) (hb : c < b)
    (θ x R : ℝ) (hi : |(i : ℝ) - θ * c - x| ≤ R) (hj : |(j : ℝ) - θ * c - x| ≤ R) :
    ∃ p : (latticeGraph 1).Walk (vtx c i) (vtx c j), IsStripWalk a b p ∧
      ∀ z ∈ p.support, |(z.2 0 : ℝ) - θ * z.1 - x| ≤ R := by
  obtain ⟨p, hp⟩ := km4_tube_vertical c i j
  refine ⟨p, ?_, ?_⟩
  · intro d hd
    have hl := (hp _ (p.dart_fst_mem_support_of_mem_darts hd)).1
    have hr := (hp _ (p.dart_snd_mem_support_of_mem_darts hd)).1
    exact km4_tube_edge_of_dart _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (Or.inr ⟨by omega, by omega⟩)
  · intro z hz
    obtain ⟨hc, hlo, hhi⟩ := hp z hz
    rw [hc, abs_le]
    have hi' := abs_le.mp hi
    have hj' := abs_le.mp hj
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij] at hlo
      rw [max_eq_right hij] at hhi
      have hl : (i : ℝ) ≤ z.2 0 := by exact_mod_cast hlo
      have hh : (z.2 0 : ℝ) ≤ j := by exact_mod_cast hhi
      exact ⟨by linarith only [hl, hi'.1], by linarith only [hh, hj'.2]⟩
    · rw [min_eq_right hij] at hlo
      rw [max_eq_left hij] at hhi
      have hl : (j : ℝ) ≤ z.2 0 := by exact_mod_cast hlo
      have hh : (z.2 0 : ℝ) ≤ i := by exact_mod_cast hhi
      exact ⟨by linarith only [hl, hj'.1], by linarith only [hh, hi'.2]⟩

/-- A rounded line at fixed transverse coordinate, with the destination height reached
by a vertical segment on the last interior column. -/
theorem km4_tube_staircase (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (a b : ℤ) (x y R : ℝ) (hab : a + 2 ≤ b) (hxy : |y - x| + 2 /
      (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ≤ R) :
    let D := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let u := vtx a (round (D * x + (θ : ℝ) * a))
    let v := vtx b (round (D * y + (θ : ℝ) * b))
    Nonempty (Km4TubePath u v (fun z => (latticeCoordinates n θ U z).1) x R) := by
  intro D u v
  let h (z : ℝ) (c : ℤ) := round (D * z + (θ : ℝ) * c)
  let f (z : Vertex 1) : ℝ := (z.2 0 : ℝ) - (θ : ℝ) * z.1
  let Q := D * R
  let Good {s t : Vertex 1} (p : (latticeGraph 1).Walk s t) :=
    IsStripWalk a b p ∧ ∀ z ∈ p.support, |f z - D * x| ≤ Q
  have hD : 0 < D := mul_pos U.transverse_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.property
  have hQ : D * |y - x| + 2 ≤ Q := by
    have hmul := (le_div_iff₀ hD).mp (show |y - x| + 2 / D ≤ Q / D by
      change _ ≤ (D * R) / D
      rw [mul_comm D, mul_div_cancel_right₀ _ hD.ne']
      exact hxy)
    rw [add_mul, div_mul_cancel₀ _ hD.ne', mul_comm |y - x|] at hmul
    exact hmul
  have hxQ : 2 ≤ Q := (le_add_of_nonneg_left (mul_nonneg hD.le (abs_nonneg _))).trans hQ
  have offset (z : ℝ) (c : ℤ) :
      |f (vtx c (h z c)) - D * z| ≤ 1 / 2 := by
    change |(h z c : ℝ) - (θ : ℝ) * c - D * z| ≤ _
    rw [sub_sub, add_comm, abs_sub_comm]
    exact abs_sub_round _
  have move (c c' j : ℤ) (hc : |c' - c| ≤ 1) :
      |f (vtx c' j) - D * x| ≤ |f (vtx c j) - D * x| + 1 := by
    have he : f (vtx c' j) - D * x =
        f (vtx c j) - D * x - (θ : ℝ) * ((c' : ℝ) - c) := by dsimp [f, vtx]; ring
    rw [he]
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hθ).trans (by exact_mod_cast hc)
  have join {s t z : Vertex 1} {p : (latticeGraph 1).Walk s t} {q : (latticeGraph 1).Walk t z}
      (hp : Good p) (hq : Good q) : Good (p.append q) :=
    ⟨hp.1.append hq.1, fun _ hw => ((Walk.mem_support_append_iff p q).mp hw).elim (hp.2 _) (hq.2 _)⟩
  have initial (m : ℕ) (hm : a + m < b) :
      ∃ p : (latticeGraph 1).Walk u (vtx (a + m) (h x (a + m))), Good p := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact ⟨Walk.nil, (fun d hd => (by simp only [Walk.darts_nil, List.not_mem_nil] at hd)),
        fun z hz => by
          simp only [Walk.support_nil, List.mem_singleton] at hz
          rw [hz]
          exact (offset x a).trans (by linarith only [hxQ])⟩
    | succ m ih =>
      let c : ℤ := a + m
      have hc : a ≤ c := by dsimp [c]; omega
      have hc' : c + 1 < b := by dsimp [c]; omega
      obtain ⟨p, hp⟩ := ih (by dsimp [c] at hc'; omega)
      obtain ⟨q, hqs, hq⟩ := km4_tube_horizontal_step hc hc'.le (h := h x c)
      have hqx := offset x c
      have hqx' := (move c (c + 1) (h x c) (by rw [add_sub_cancel_left, abs_one])).trans
        (add_le_add_left hqx 1)
      obtain ⟨s, hs, hsup⟩ := km4_tube_vertical_step (by omega : a < c + 1) hc' θ (D * x) Q
        (hqx'.trans (by linarith only [hxQ]))
        ((offset x (c + 1)).trans (by linarith only [hxQ]))
      have he : a + ((m + 1 : ℕ) : ℤ) = c + 1 := by dsimp [c]; omega
      rw [he]
      refine ⟨(p.append q).append s, join (join hp ⟨hqs, ?_⟩) ⟨hs, hsup⟩⟩
      intro z hz
      rcases hq z hz with rfl | rfl
      · exact hqx.trans (by linarith only [hxQ])
      · exact hqx'.trans (by linarith only [hxQ])
  have hb₀ : a < b - 1 := by omega
  let m := (b - 1 - a).toNat
  have hm : a + (m : ℤ) = b - 1 := by dsimp [m]; omega
  obtain ⟨p, hp⟩ := initial m (by rw [hm]; omega)
  revert p hp
  rw [hm]
  intro p hp
  have hv : |f v - D * x| ≤ D * |y - x| + 1 / 2 := by
    have hh := abs_sub_le (f v) (D * y) (D * x)
    rw [← mul_sub, abs_mul, abs_of_pos hD] at hh
    exact hh.trans (by linarith only [offset y b])
  have hprev : |f (vtx (b - 1) (h y b)) - D * x| ≤ Q := by
    have hh := (move b (b - 1) (h y b) (by simp)).trans (add_le_add_left hv 1)
    linarith only [hh, hQ]
  obtain ⟨q, hqs, hq⟩ := km4_tube_vertical_step hb₀ (by omega : b - 1 < b) θ (D * x) Q
    ((offset x (b - 1)).trans (by linarith only [hxQ])) hprev
  obtain ⟨s, hss, hsup⟩ := km4_tube_horizontal_step hb₀.le (by omega : b - 1 + 1 ≤ b)
    (h := h y b)
  let s' := s.copy rfl (show vtx (b - 1 + 1) (h y b) = v by rw [sub_add_cancel])
  have hsg : Good s' := by
    refine ⟨?_, ?_⟩
    · intro d hd
      exact hss d (by simpa only [s', Walk.darts_copy] using hd)
    · intro z hz
      have hz' : z ∈ s.support := by simpa only [s', Walk.support_copy] using hz
      rcases hsup z hz' with rfl | rfl
      · exact hprev
      · rw [sub_add_cancel]
        exact hv.trans (by linarith only [hQ])
  let w := (p.append q).append s'
  have hw : Good w := join (join hp ⟨hqs, hq⟩) hsg
  refine ⟨⟨w.bypass, w.bypass_isPath, hw.1.bypass, ?_⟩⟩
  intro z hz
  refine ⟨km4_tube_support_in_strip (show u.1 ≤ v.1 from by change a ≤ b; omega)
    _ hw.1.bypass z hz, ?_⟩
  change |f z / D - x| ≤ R
  rw [div_sub' hD.ne', abs_div, abs_of_pos hD]
  exact (div_le_iff₀ hD).mpr (by simpa only [Q, mul_comm x D, mul_comm R D] using hw.2 z (w.support_bypass_subset_support hz))

end FPPFluctuations.Landscape.Lattice
