module

public import FPPFluctuations.Landscape.Main.Transition.Cells.Anchor
import KPZDirectedLandscape.KPZFixedPoint.Recenter.TerminalExtension
import KPZDirectedLandscape.Brownian.Anchor.Reanchor

/-! A finite hit transform can use any enclosing terminal interval. To
compare two intervals, extend both to a common exterior pair and restrict
away the unused original terminals. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem cell_extend_terminal (h : ℝ → ℝ) {S K : Finset ℝ} (hs : S ⊆ K)
    (l r : K) (lam mu : RightHalfPlane) (s : ℝ) (left : Bool)
    (hout : if left then s < (l : ℝ) ∧ (l : ℝ) ≤ 0 ∧ ∀ x : K, (l : ℝ) ≤ x
      else (r : ℝ) < s ∧ 0 ≤ (r : ℝ) ∧ ∀ x : K, (x : ℝ) ≤ r) :
    let M := K ∪ {s}
    let inc (x : K) : M := ⟨x, Finset.mem_union_left _ x.property⟩
    let t : M := ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    let hm : S ⊆ M := fun _ hx => Finset.mem_union_left _ (hs hx)
    (∫ Y, cellGridHit h hm (if left then t else inc l) (if left then inc r else t) lam mu Y
      ∂Brownian.gridLebesgue 0 M) =
      ∫ Y, cellGridHit h hs l r lam mu Y ∂Brownian.gridLebesgue 0 K := by
  classical
  dsimp only
  let M := K ∪ {s}
  let inc (x : K) : M := ⟨x, Finset.mem_union_left _ x.property⟩
  let t : M := ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let hm : S ⊆ M := fun _ hx => Finset.mem_union_left _ (hs hx)
  let F := cellGridHit h hs l r lam mu
  have hf := measurable_cellGridHit h hs l r lam mu
  have hi := integrable_cellGridHit h hs l r 0 lam mu
  cases left
  · have he := (KPZFixedPoint.recenter_extendTerminal 0 s K r mu (Or.inr hout) F hf hi).2
    have hw (Y : M → ℝ) :
        cellGridHit h hm (inc l) t lam mu Y =
        F (Y ∘ inc) * Complex.exp ((mu : ℂ) * (Y t - Y (inc r) : ℝ) -
          |s - r.val| * (mu : ℂ) ^ 2) := by
      unfold F cellGridHit
      dsimp only [Function.comp_apply]
      split_ifs
      · rw [← Complex.exp_add, abs_of_pos (sub_pos.mpr hout.1)]
        congr 1
        dsimp only [t, inc]
        push_cast
        ring
      · rw [zero_mul]
    change (∫ Y, cellGridHit h hm (inc l) t lam mu Y ∂Brownian.gridLebesgue 0 M) = _
    simp_rw [hw]
    exact he
  · have he := (KPZFixedPoint.recenter_extendTerminal 0 s K l lam (Or.inl hout) F hf hi).2
    have hw (Y : M → ℝ) :
        cellGridHit h hm t (inc r) lam mu Y =
        F (Y ∘ inc) * Complex.exp ((lam : ℂ) * (Y t - Y (inc l) : ℝ) -
          |s - l.val| * (lam : ℂ) ^ 2) := by
      unfold F cellGridHit
      dsimp only [Function.comp_apply]
      split_ifs
      · rw [← Complex.exp_add, abs_of_neg (sub_neg.mpr hout.1)]
        congr 1
        dsimp only [t, inc]
        push_cast
        ring
      · rw [zero_mul]
    change (∫ Y, cellGridHit h hm t (inc r) lam mu Y ∂Brownian.gridLebesgue 0 M) = _
    simp_rw [hw]
    exact he

private theorem cell_extend_both (h : ℝ → ℝ) {S K : Finset ℝ} (hs : S ⊆ K) (l r : K)
    (lam mu : RightHalfPlane) (u v : ℝ) (hu : u < l.val) (hv : r.val < v)
    (hl : l.val ≤ 0) (hr : 0 ≤ r.val) (hK : ∀ x : K, l.val ≤ x.val ∧ x.val ≤ r.val) :
    let J := insert u (insert v S)
    let hj : S ⊆ J := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    let uj : J := ⟨u, Finset.mem_insert_self _ _⟩
    let vj : J := ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    (∫ Y, cellGridHit h hj uj vj lam mu Y ∂Brownian.gridLebesgue 0 J) =
      ∫ Y, cellGridHit h hs l r lam mu Y ∂Brownian.gridLebesgue 0 K := by
  classical
  dsimp only
  let M := K ∪ {u}
  let N := M ∪ {v}
  let um : M := ⟨u, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let rm : M := ⟨r, Finset.mem_union_left _ r.property⟩
  let hm : S ⊆ M := fun _ hx => Finset.mem_union_left _ (hs hx)
  have he := cell_extend_terminal h hs l r lam mu u true ⟨hu, hl, fun x => (hK x).1⟩
  have hM (x : M) : x.val ≤ rm.val := by
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact (hK ⟨x, hx⟩).2
    · have hxu : x.val = u := Finset.mem_singleton.mp hx
      exact hxu.le.trans (hu.le.trans ((hK r).1))
  have hf := cell_extend_terminal h hm um rm lam mu v false ⟨hv, hr, hM⟩
  let J := insert u (insert v S)
  let hj : S ⊆ J := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  let uj : J := ⟨u, Finset.mem_insert_self _ _⟩
  let vj : J := ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hjN : J ⊆ N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_left _ um.property
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (hm hx)
  exact (integral_cellGridHit_restrict h hj hjN uj vj 0 lam mu).symm.trans (hf.trans he)

/-- The frozen transform agrees with the hit integral on every grid that
contains the tests and the chosen terminals enclosing zero and the tests. -/
theorem gridBarrierTransform_eq_cellTerminal (h : ℝ → ℝ) {S K : Finset ℝ}
    (hs : S ⊆ K) (l r : K) (hl : l.val ≤ 0) (hr : 0 ≤ r.val)
    (hS : ∀ x ∈ S, l.val ≤ x ∧ x ≤ r.val) (a : ℝ) (lam mu : RightHalfPlane) :
    gridBarrierTransform h S lam mu =
      ∫ Y, cellGridHit h hs l r lam mu Y ∂Brownian.gridLebesgue a K := by
  classical
  rw [← Brownian.gridLebesgue_reanchor K 0 a]
  by_cases hn : S.Nonempty
  · let w : FiniteWedge := ⟨S, hn, fun x => h x⟩
    let I := wedgeGrid w
    let p : I := ⟨-wedgeRadius w, by simp [I, wedgeGrid]⟩
    let t : I := ⟨wedgeRadius w, by simp [I, wedgeGrid]⟩
    let hi : S ⊆ I := fun _ hx => by simp [I, w, wedgeGrid, hx]
    have hR : 0 ≤ wedgeRadius w := by
      unfold wedgeRadius
      exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hI (x : I) : p.val ≤ x.val ∧ x.val ≤ t.val := by
      have hx := x.property
      simp only [I, wedgeGrid, Finset.mem_insert] at hx
      rcases hx with hx | hx | hx
      · change -wedgeRadius w ≤ x.val ∧ x.val ≤ wedgeRadius w
        rw [hx]
        exact ⟨le_rfl, (neg_nonpos.mpr hR).trans hR⟩
      · change -wedgeRadius w ≤ x.val ∧ x.val ≤ wedgeRadius w
        rw [hx]
        exact ⟨(neg_nonpos.mpr hR).trans hR, le_rfl⟩
      · exact abs_le.mp (Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem abs hx)))
    let D := insert l.val (insert r.val S)
    let hd : S ⊆ D := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    let ld : D := ⟨l, Finset.mem_insert_self _ _⟩
    let rd : D := ⟨r, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hDK : D ⊆ K := by
      intro x hx
      simp only [D, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact l.property
      · exact r.property
      · exact hs hx
    have hD (x : D) : ld.val ≤ x.val ∧ x.val ≤ rd.val := by
      have hx := x.property
      simp only [D, Finset.mem_insert] at hx
      change l.val ≤ x.val ∧ x.val ≤ r.val
      rcases hx with hx | hx | hx
      · rw [hx]
        exact ⟨le_rfl, hl.trans hr⟩
      · rw [hx]
        exact ⟨hl.trans hr, le_rfl⟩
      · exact hS x hx
    let u := min p.val l.val - 1
    let v := max t.val r.val + 1
    have hup : u < p.val := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
    have hul : u < ld.val := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
    have htv : t.val < v := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hrv : rd.val < v := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have e₁ := cell_extend_both h hi p t lam mu u v hup htv (neg_nonpos.mpr hR) hR hI
    have e₂ := cell_extend_both h hd ld rd lam mu u v hul hrv hl hr hD
    exact (gridBarrierTransform_eq_cellGridHit h hn lam mu).trans
      (e₁.symm.trans (e₂.trans (integral_cellGridHit_restrict h hd hDK ld rd 0 lam mu).symm))
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    simp [gridBarrierTransform, cellGridHit]

end FPPFluctuations.Landscape.Transition
