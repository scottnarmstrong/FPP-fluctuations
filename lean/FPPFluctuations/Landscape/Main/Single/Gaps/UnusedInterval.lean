module

public import FPPFluctuations.Landscape.Main.Single.Dual.Maxima
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius
import FPPFluctuations.Landscape.Main.Single.Stabilize.Truncation
import Mathlib.Algebra.BigOperators.Intervals

/-! Locating an unused interval after expanding endpoint increments (ls:332–363). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- An entry of the cumulant after splitting the path at the grid nodes. -/
inductive SingleGapReadout where
  | height (x : ℝ)
  | increment (x y : ℝ)
  | central

/-- The window must contain both ends of each increment and all central sites. -/
def SingleGapReadout.inWindow (f : FiniteWedge) (l r : ℝ) : SingleGapReadout → Prop
  | .height x => x ∈ Icc l r
  | .increment x y => x ∈ Icc l r ∧ y ∈ Icc l r
  | .central => (0 : ℝ) ∈ Icc l r ∧ ∀ x : f.sites, (x : ℝ) ∈ Icc l r

/-- A cumulant entry before applying the backward height-change identity. -/
noncomputable def SingleGapReadout.eval (f : FiniteWedge) (Y : C(ℝ, ℝ)) (D : ℝ → ℝ) :
    SingleGapReadout → ℝ
  | .height x => D x
  | .increment x y => Y x - Y y
  | .central => centeredWedgeMaximum f Y

/-- Equally spaced nodes between the center cutoff and the endpoint, in the chosen orientation. -/
noncomputable def singleGapNode (n : ℕ) (b R : ℝ) (k : ℕ) : ℝ :=
  b + k * ((R - b) / (n + 1))

/-- The option with no outer index gives the increment from zero to the center cutoff. -/
noncomputable def singleGapPiece (s : ℝ) (n : ℕ) (b R : ℝ) : Option (Fin (n + 1)) → SingleGapReadout
  | none => .increment (s * b) 0
  | some k => .increment (s * singleGapNode n b R (k + 1)) (s * singleGapNode n b R k)

private theorem gap_node_zero (n : ℕ) (b R : ℝ) : singleGapNode n b R 0 = b := by
  simp [singleGapNode]

private theorem gap_node_last (n : ℕ) (b R : ℝ) : singleGapNode n b R (n + 1) = R := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp [singleGapNode]
  push_cast
  field_simp
  ring

/-- All pieces, including the central one, telescope to the endpoint increment. -/
theorem single_gap_sum_piece (s : ℝ) (n : ℕ) (b R : ℝ) (f : FiniteWedge)
    (Y : C(ℝ, ℝ)) (D : ℝ → ℝ) :
    ∑ k, (singleGapPiece s n b R k).eval f Y D = Y (s * R) - Y 0 := by
  rw [Fintype.sum_option]
  change Y (s * b) - Y 0 +
      (∑ k : Fin (n + 1), (Y (s * singleGapNode n b R (k + 1)) -
        Y (s * singleGapNode n b R k))) = _
  rw [← Finset.sum_range (n := n + 1) (fun k => Y (s * singleGapNode n b R (k + 1)) -
    Y (s * singleGapNode n b R k)),
    Finset.sum_range_sub (fun k => Y (s * singleGapNode n b R k)),
    gap_node_zero, gap_node_last]
  ring

/-- At most one outer interval is chosen by each cumulant slot. -/
theorem single_gap_exists_unused {n : ℕ} (a : Fin n → Option (Fin (n + 1))) :
    ∃ k : Fin (n + 1), ∀ i, a i ≠ some k := by
  classical
  by_contra! h
  let g (i : Fin n) : Fin (n + 1) := (a i).getD 0
  have hg (k : Fin (n + 1)) : ∃ i, g i = k := by
    obtain ⟨i, hi⟩ := h k
    exact ⟨i, by simp [g, hi]⟩
  have hcard := Fintype.card_le_of_surjective g hg
  simp only [Fintype.card_fin, Nat.not_succ_le_self] at hcard

private theorem gap_node_monotone (n : ℕ) {b R : ℝ} (hbR : b ≤ R) :
    Monotone (singleGapNode n b R) := by
  intro i j hij
  unfold singleGapNode
  gcongr

private theorem gap_node_gap (n : ℕ) {b R : ℝ} (hR : 2 * b ≤ R) (k : ℕ) :
    R / (2 * ((n : ℝ) + 1)) ≤ singleGapNode n b R (k + 1) - singleGapNode n b R k := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have he : singleGapNode n b R (k + 1) - singleGapNode n b R k =
      (R - b) / ((n : ℝ) + 1) := by
    unfold singleGapNode
    push_cast
    ring
  rw [he, ← div_div]
  exact div_le_div_of_nonneg_right (by linarith only [hR]) hden.le

/-- The support test with coordinates oriented toward the corrected endpoint. -/
private def gapOriented (f : FiniteWedge) (s l r : ℝ) : SingleGapReadout → Prop
  | .height x => s * x ∈ Icc l r
  | .increment x y => s * x ∈ Icc l r ∧ s * y ∈ Icc l r
  | .central => (0 : ℝ) ∈ Icc l r ∧ ∀ x : f.sites, s * (x : ℝ) ∈ Icc l r

private theorem gap_oriented_neg (f : FiniteWedge) (l r : ℝ) (A : SingleGapReadout) :
    gapOriented f (-1) l r A → A.inWindow f (-r) (-l) := by
  have hu {x : ℝ} (hx : -1 * x ∈ Icc l r) : x ∈ Icc (-r) (-l) := by
    constructor <;> linarith only [hx.1, hx.2]
  cases A
  · exact hu
  · exact fun h => ⟨hu h.1, hu h.2⟩
  · exact fun h => ⟨hu (by simpa using h.1), fun x => hu (h.2 x)⟩

private theorem gap_oriented_pos (f : FiniteWedge) (l r : ℝ) (A : SingleGapReadout) :
    gapOriented f 1 l r A → A.inWindow f l r := by
  cases A <;> simp only [gapOriented, SingleGapReadout.inWindow, one_mul, imp_self]

/-- Every entry lies in a single window when its chosen outer piece avoids the unused
interval. The corrected endpoint and an entry from another coordinate lie on opposite sides. -/
theorem single_gap_separate {n : ℕ} (f : FiniteWedge) {b R : ℝ}
    (hb : 0 ≤ b) (hf : wedgeRadius f ≤ b) (hR : 2 * b ≤ R)
    (s : ℝ) (hs : s = -1 ∨ s = 1)
    (a : Fin n → Fin 3) (e : Fin n → Bool) (k : Fin n → Option (Fin (n + 1)))
    (j : Fin (n + 1)) (hj : ∀ i, k i ≠ some j)
    (A : Fin n → SingleGapReadout)
    (hA : ∀ i, A i =
      if a i = 2 then .central else
      if a i = (if s = -1 then 0 else 1) then
        if e i then .height (s * R) else singleGapPiece s n b R (k i)
      else if e i then .height (-s * R) else .increment (-s * R) 0) :
    ∃ l r : ℝ, (1 / (2 * ((n : ℝ) + 1))) * R ≤ l - r ∧
      ∃ I : Finset (Fin n),
        (∀ i ∈ I, (A i).inWindow f (-R) r) ∧
        (∀ i ∉ I, (A i).inWindow f l R) ∧
        (∀ i i', a i = (if s = -1 then 0 else 1) → e i = true →
          a i' ≠ a i → (i ∈ I ↔ i' ∉ I)) := by
  classical
  let side (i : Fin n) : Prop := a i = (if s = -1 then 0 else 1) ∧
    (e i = true ∨ ∃ h : Fin (n + 1), k i = some h ∧ j < h)
  let u := singleGapNode n b R j
  let v := singleGapNode n b R (j + 1)
  have hbR : b ≤ R := by linarith only [hb, hR]
  have hmono := gap_node_monotone n hbR
  have hnode (m : ℕ) (hm : m ≤ n + 1) : singleGapNode n b R m ∈ Icc b R := by
    exact ⟨by simpa only [gap_node_zero] using hmono (Nat.zero_le m),
      by simpa only [gap_node_last] using hmono hm⟩
  have hu : u ∈ Icc b R := hnode j (Nat.le_of_lt j.isLt)
  have hv : v ∈ Icc b R := hnode (j + 1) j.isLt
  have hsep : (1 / (2 * ((n : ℝ) + 1))) * R ≤ v - u := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using gap_node_gap n hR j
  have hpos : 0 ≤ R := hb.trans hbR
  have hcenter {x : ℝ} (hx : |x| ≤ b) : s * x ∈ Icc (-R) u := by
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    rcases hs with rfl | rfl <;> constructor <;>
      linarith only [hx₁, hx₂, hu.1, hbR]
  have h0 : 0 ∈ Icc (-R) u := by simpa only [mul_zero] using hcenter (x := 0) (by simpa using hb)
  have hread (i : Fin n) :
      if side i then gapOriented f s v R (A i) else gapOriented f s (-R) u (A i) := by
    have hsign : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hmul (x : ℝ) : s * (s * x) = x := by rw [← mul_assoc, hsign, one_mul]
    have hmul' (x : ℝ) : s * (-s * x) = -x := by rw [neg_mul, mul_neg, hmul]
    rw [hA]
    by_cases ha : a i = 2
    · have hnot : ¬ side i := by
        rcases hs with rfl | rfl <;> norm_num [side, ha]
      simp only [ha, ite_true, hnot, ite_false, gapOriented]
      exact ⟨h0, fun x => hcenter ((single_stabilize_site_bound f x).trans hf)⟩
    simp only [ha, ite_false]
    by_cases haa : a i = (if s = -1 then 0 else 1)
    · simp only [haa, ite_true]
      by_cases he : e i = true
      · have hnear : side i := ⟨haa, Or.inl he⟩
        simp only [he, ite_true, hnear, gapOriented, hmul]
        exact ⟨hv.2, le_rfl⟩
      · have hefalse : e i = false := Bool.eq_false_iff.mpr he
        simp only [hefalse, Bool.false_eq_true, ite_false]
        rcases Option.eq_none_or_eq_some (k i) with hk | ⟨m, hk⟩
        · have hnot : ¬ side i := by simp [side, hefalse, hk]
          simp only [hnot, ite_false, hk, singleGapPiece, gapOriented, hmul, mul_zero]
          exact ⟨⟨by linarith only [hb, hpos], hu.1⟩, h0⟩
        · have hmj : m ≠ j := fun heq => hj i (hk.trans (congrArg some heq))
          rcases lt_or_gt_of_ne hmj with hlt | hgt
          · have hnot : ¬ side i := by simp [side, hefalse, hk, hlt.not_gt]
            simp only [hnot, ite_false, hk, singleGapPiece, gapOriented, hmul]
            exact ⟨⟨by linarith only [(hnode _ m.isLt).1, hb, hpos], hmono hlt⟩,
              ⟨by linarith only [(hnode _ m.isLt.le).1, hb, hpos], hmono hlt.le⟩⟩
          · have hnear : side i := ⟨haa, Or.inr ⟨m, hk, hgt⟩⟩
            simp only [hnear, ite_true, hk, singleGapPiece, gapOriented, hmul]
            exact ⟨⟨hmono (show j.val + 1 ≤ m.val + 1 from Nat.succ_le_succ hgt.le),
                (hnode _ m.isLt).2⟩, ⟨hmono hgt, (hnode _ m.isLt.le).2⟩⟩
    · have hnot : ¬ side i := fun hi => haa hi.1
      simp only [haa, hnot, ite_false]
      have hfar : -R ∈ Icc (-R) u := ⟨le_rfl, h0.1.trans h0.2⟩
      by_cases he : e i = true
      · simp only [he, ite_true, gapOriented, hmul']
        exact hfar
      · have hefalse : e i = false := Bool.eq_false_iff.mpr he
        simp only [hefalse, Bool.false_eq_true, ite_false, gapOriented, hmul', mul_zero]
        exact ⟨hfar, h0⟩
  rcases hs with rfl | rfl
  · let I := Finset.univ.filter side
    have hI (i) : i ∈ I ↔ side i := by simp [I]
    refine ⟨-u, -v, by linarith only [hsep], I, ?_, ?_, ?_⟩
    · intro i hi
      apply gap_oriented_neg
      simpa only [(hI i).mp hi, ite_true] using hread i
    · intro i hi
      have hh := gap_oriented_neg f (-R) u (A i)
        (by simpa only [mt (hI i).mpr hi, ite_false] using hread i)
      simpa only [neg_neg] using hh
    · intro i i' hi he hd
      exact iff_of_true ((hI i).mpr ⟨hi, Or.inl he⟩)
        (fun h => hd (((hI i').mp h).1.trans hi.symm))
  · let I := Finset.univ.filter fun i => ¬ side i
    have hI (i) : i ∈ I ↔ ¬ side i := by simp [I]
    refine ⟨v, u, hsep, I, ?_, ?_, ?_⟩
    · intro i hi
      apply gap_oriented_pos
      simpa only [(hI i).mp hi, ite_false] using hread i
    · intro i hi
      apply gap_oriented_pos
      simpa only [not_not.mp (mt (hI i).mpr hi), ite_true] using hread i
    · intro i i' hi he hd
      exact iff_of_false (fun h => (hI i).mp h ⟨hi, Or.inl he⟩)
        (fun h => h ((hI i').mpr (fun h' => hd (h'.1.trans hi.symm))))

end FPPFluctuations.Landscape.Single

end
