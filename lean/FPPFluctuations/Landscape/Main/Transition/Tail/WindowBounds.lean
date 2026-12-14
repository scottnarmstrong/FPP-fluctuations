module

public import FPPFluctuations.Landscape.Main.Transition.Window.WindowAnalytic
public import FPPFluctuations.Landscape.Main.Transition.Cells.Anchor
import FPPFluctuations.Landscape.Main.Transition.Tail.CellEstimate
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.DenseEmbedding

/-! Summable cell majorants and passage to the compact-window transforms
along nested finite grids (landscape.tex lines 661–663). -/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

theorem summable_tail_cellMajorant (A d B : ℝ) (hA : 0 ≤ A) (hd : 0 < d) :
    Summable (fun n : ℕ => A * Real.exp (-d * (n : ℝ) ^ 2 + B * ((n : ℝ) + 1))) := by
  let K := B + (B + 1) ^ 2 / (4 * d)
  have he (x : ℝ) : -d * x ^ 2 + B * (x + 1) ≤ -x + K := by
    have h' : -d * x ^ 2 + B * (x + 1) + x - B ≤ (B + 1) ^ 2 / (4 * d) := by
      apply (le_div_iff₀ (show 0 < 4 * d by positivity)).mpr
      nlinarith only [sq_nonneg (2 * d * x - (B + 1))]
    dsimp [K]
    linarith only [h']
  have hs : Summable (fun n : ℕ => Real.exp ((n : ℝ) * -1)) :=
    Real.summable_exp_nat_mul_iff.mpr (by norm_num)
  refine (hs.mul_left (A * Real.exp K)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  calc
    _ ≤ A * Real.exp (-(n : ℝ) + K) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he _)) hA
    _ = _ := by rw [Real.exp_add, mul_neg_one]; ring

/-- The subgrid in the closed interval of radius (n). -/
@[expose] noncomputable def tailGridAt (S : Finset ℝ) (n : ℕ) : Finset ℝ := by
  classical
  exact S.filter fun x => x ∈ Icc (-(n : ℝ)) n

/-- A window increment uses the right cell first, then the left cell. -/
theorem norm_tailGridAt_succ_sub_le (h : ℝ → ℝ) (S : Finset ℝ)
    (lam mu : RightHalfPlane) (n : ℕ) (E : ℝ)
    (hcell : ∀ (I J : Finset ℝ) (left : Bool),
      (∀ x ∈ I, if left then x ∈ Icc (-(n : ℝ)) ((n : ℝ) + 1) else x ∈ Icc (-(n : ℝ)) n) →
      (∀ x ∈ J, if left then x ∈ Ico (-(n : ℝ) - 1) (-(n : ℝ))
        else x ∈ Ioc (n : ℝ) ((n : ℝ) + 1)) →
      ‖gridBarrierTransform h (I ∪ J) lam mu - gridBarrierTransform h I lam mu‖ ≤ E) :
    ‖gridBarrierTransform h (tailGridAt S (n + 1)) lam mu -
      gridBarrierTransform h (tailGridAt S n) lam mu‖ ≤ 2 * E := by
  classical
  let q := (n : ℝ)
  let I := tailGridAt S n
  let R := S.filter fun x => x ∈ Ioc q (q + 1)
  let L := S.filter fun x => x ∈ Ico (-q - 1) (-q)
  have hi (x : ℝ) (hx : x ∈ I) : x ∈ Icc (-q) q := (Finset.mem_filter.mp hx).2
  have hr (x : ℝ) (hx : x ∈ R) : x ∈ Ioc q (q + 1) := (Finset.mem_filter.mp hx).2
  have hl (x : ℝ) (hx : x ∈ L) : x ∈ Ico (-q - 1) (-q) := (Finset.mem_filter.mp hx).2
  have hir (x : ℝ) (hx : x ∈ I ∪ R) : x ∈ Icc (-q) (q + 1) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨(hi x hx).1, (hi x hx).2.trans (le_add_of_nonneg_right zero_le_one)⟩
    · exact ⟨(neg_le_self (Nat.cast_nonneg n)).trans (hr x hx).1.le, (hr x hx).2⟩
  have H : (I ∪ R) ∪ L = tailGridAt S (n + 1) := by
    ext x
    simp only [I, R, L, tailGridAt, Finset.mem_union, Finset.mem_filter, Nat.cast_add, Nat.cast_one]
    change ((x ∈ S ∧ x ∈ Icc (-q) q) ∨ (x ∈ S ∧ x ∈ Ioc q (q + 1))) ∨ _ ↔ _
    constructor
    · rintro ((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩)
      · exact ⟨hx, by constructor <;> linarith [h.1, h.2]⟩
      · exact ⟨hx, by constructor <;> linarith [h.1, h.2, Nat.cast_nonneg (α := ℝ) n]⟩
      · exact ⟨hx, by constructor <;> linarith [h.1, h.2, Nat.cast_nonneg (α := ℝ) n]⟩
    · rintro ⟨hx, h⟩
      rcases lt_or_ge x (-q) with hxl | hxi
      · exact Or.inr ⟨hx, by constructor <;> linarith [h.1]⟩
      rcases le_or_gt x q with hxr | hxr
      · exact Or.inl (Or.inl ⟨hx, hxi, hxr⟩)
      · exact Or.inl (Or.inr ⟨hx, hxr, h.2⟩)
  have hb₁ := hcell I R false hi hr
  have hb₂ := hcell (I ∪ R) L true hir hl
  rw [← H]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (gridBarrierTransform h (I ∪ R) lam mu) _).trans
    ((add_le_add hb₂ hb₁).trans_eq (by ring))

private theorem exists_tail_dense_grid (n : ℕ) :
    ∃ S : ℕ → Finset ℝ, (∀ j, 0 ∈ S j) ∧ Monotone S ∧
      closure (⋃ j, (S j : Set ℝ)) = Icc (-(n : ℝ)) n := by
  classical
  let I := Icc (-(n : ℝ)) (n : ℝ)
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
  let : Nonempty I := ⟨⟨0, h0⟩⟩
  let r (i : ℕ) : ℝ := (denseSeq I i).val
  let S (j : ℕ) := insert (0 : ℝ) ((Finset.range j).image r)
  refine ⟨S, fun j => Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro j k hjk
    exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hjk))
  have hr : closure (range r) = I := by
    rw [show range r = Subtype.val '' range (denseSeq I) from range_comp Subtype.val (denseSeq I),
      isClosed_Icc.isClosedEmbedding_subtypeVal.closure_image_eq,
      (denseRange_denseSeq I).closure_range, image_univ, Subtype.range_coe]
  apply le_antisymm
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨i, _, rfl⟩
    · exact h0
    · exact (denseSeq I i).property
  · change I ⊆ _
    rw [← hr]
    apply closure_mono
    rintro _ ⟨j, rfl⟩
    exact mem_iUnion.mpr ⟨j + 1, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem r (Finset.mem_range.mpr (Nat.lt_succ_self j)))⟩

private theorem tailGridAt_dense_pair (n : ℕ) :
    ∃ S : ℕ → Finset ℝ, ∀ k ∈ ({n, n + 1} : Finset ℕ),
      (∀ j, (tailGridAt (S j) k).Nonempty) ∧ Monotone (fun j => tailGridAt (S j) k) ∧
      closure (⋃ j, (tailGridAt (S j) k : Set ℝ)) = Icc (-(k : ℝ)) k := by
  classical
  obtain ⟨S₀, hS₀, hm₀, hd₀⟩ := exists_tail_dense_grid n
  obtain ⟨S₁, hS₁, hm₁, hd₁⟩ := exists_tail_dense_grid (n + 1)
  let S (j : ℕ) := S₀ j ∪ S₁ j
  refine ⟨S, fun k hk => ⟨fun j => ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (hS₀ j), neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩⟩,
    fun j l hjl => Finset.filter_subset_filter _ (Finset.union_subset_union (hm₀ hjl) (hm₁ hjl)), ?_⟩⟩
  have hd (P : ℕ → Finset ℝ) (hP : ∀ j, P j ⊆ S j)
      (hdP : closure (⋃ j, (P j : Set ℝ)) = Icc (-(k : ℝ)) k) :
      closure (⋃ j, (tailGridAt (S j) k : Set ℝ)) = Icc (-(k : ℝ)) k := by
    apply le_antisymm
    · exact closure_minimal (iUnion_subset fun _ _ hx => (Finset.mem_filter.mp hx).2) isClosed_Icc
    · rw [← hdP]
      apply closure_mono
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      have hI : x ∈ Icc (-(k : ℝ)) k := hdP ▸ subset_closure hx
      exact mem_iUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hP j hj, hI⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hd S₀ (fun _ => Finset.subset_union_left) hd₀
  · exact hd S₁ (fun _ => Finset.subset_union_right) hd₁

theorem norm_windowTransform_increment_le {M c : ℝ} (hc : 0 < c)
    (L U : Set RightHalfPlane) (hL : IsCompact L) (hU : IsCompact U) :
    ∃ major : ℕ → ℝ, Summable major ∧
      ∀ (h : C(ℝ, ℝ)), (∀ x, h x ≤ M - c * x ^ 2) →
        ∀ lam ∈ L, ∀ mu ∈ U, ∀ n : ℕ,
          ‖windowTransform h (n + 1) lam mu - windowTransform h n lam mu‖ ≤ major n := by
  classical
  obtain ⟨A, d, B, hA, hd, _, hcell⟩ := norm_gridBarrierTransform_add_cell_le_compact (M := M)
    hc L U hL hU
  let major (n : ℕ) := 2 * A * Real.exp (-d * (n : ℝ) ^ 2 + B * ((n : ℝ) + 1))
  refine ⟨major, summable_tail_cellMajorant _ d B (by positivity) hd, ?_⟩
  intro h hh lam hlam mu hmu n
  obtain ⟨S, hS⟩ := tailGridAt_dense_pair n
  have ht (k : ℕ) (hk : k ∈ ({n, n + 1} : Finset ℕ)) :
      Tendsto (fun j => gridBarrierTransform h (tailGridAt (S j) k) lam mu)
        atTop (𝓝 (windowTransform h k lam mu)) := by
    obtain ⟨hne, hm, hdense⟩ := hS k hk
    have hh := tendsto_windowWedge_windowTransform h (k : ℝ≥0)
      (fun j => tailGridAt (S j) k) hne hm (by simpa only [NNReal.coe_natCast] using hdense) lam mu
    apply hh.congr
    intro j
    rw [gridBarrierTransform, dite_eq_left (hne j)]
  have ht₀ := ht n (Finset.mem_insert_self _ _)
  have ht₁ := ht (n + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hlim := (ht₁.sub ht₀).norm
  rw [Nat.cast_add, Nat.cast_one] at hlim
  refine le_of_tendsto hlim (Eventually.of_forall fun j => ?_)
  have hj := norm_tailGridAt_succ_sub_le h (S j) lam mu n
    (A * Real.exp (-d * (n : ℝ) ^ 2 + B * ((n : ℝ) + 1)))
    (fun I J left hi hj => hcell h hh n (Nat.cast_nonneg _) I J left hi hj lam hlam mu hmu)
  exact hj.trans_eq (by unfold major; ring)

end FPPFluctuations.Landscape.Transition
