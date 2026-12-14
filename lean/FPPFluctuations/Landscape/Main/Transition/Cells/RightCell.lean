module

public import FPPFluctuations.Landscape.Main.Transition.Cells.Terminal
import Mathlib.MeasureTheory.Integral.Prod

/-! The finite right-cell identity (landscape.tex lines 643–653).

For the first-hit decomposition, order the tested sites by their time on the
chosen ray, allowing time zero on the left. The event that a given site is
first is the hit at that site intersected with strict avoidance at every
earlier site. These events are disjoint and their union is the full hit
event. On each event the remainder of the terminal exponential is the
normalized exponential of the independent increment from that site to the
terminal. Its integral is one by the complex Gaussian MGF, the same
calculation used by the terminal extension. At a terminal hit the remainder
is identically one. Thus on the left the avoidance expectation is the free
factor exp(lam * z) minus the sum of first-hit expectations, each weighted
only up to its hit time. An empty set of tests gives an empty sum. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

noncomputable def rightCellIntegrand (h : ℝ → ℝ) (S J : Finset ℝ) (q : ℝ) (L : ℝ≥0)
    (lam mu : RightHalfPlane) (z : ℝ) (B : C(ℝ, ℝ)) : ℂ := by
  classical
  exact if (∀ x ∈ S, h x < z + B (x - q)) ∧ (∃ x ∈ J, z + B (x - q) ≤ h x) then
    Complex.exp ((lam : ℂ) * (z + B (-(L : ℝ))) + (mu : ℂ) * (z + B 1) -
      (L : ℝ) * (lam : ℂ) ^ 2 - (mu : ℂ) ^ 2)
  else 0

private theorem rightCell_sub_hit (h : ℝ → ℝ) (S J : Finset ℝ) (q : ℝ) (L : ℝ≥0)
    (lam mu : RightHalfPlane) (z : ℝ) (B : C(ℝ, ℝ)) :
    let c : ℂ := -(L : ℝ) * (lam : ℂ) ^ 2 - (mu : ℂ) ^ 2
    cellPathHit h (S ∪ J) q (q - L) (q + 1) lam mu c z B -
      cellPathHit h S q (q - L) (q + 1) lam mu c z B =
      rightCellIntegrand h S J q L lam mu z B := by
  classical
  dsimp only
  have he (K : Finset ℝ) :
      (∃ x : K, z + B ((x : ℝ) - q) ≤ h x) ↔
        ∃ x ∈ K, z + B (x - q) ≤ h x :=
    ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, hh⟩ => ⟨⟨x, hx⟩, hh⟩⟩
  have hu : (∃ x ∈ S ∪ J, z + B (x - q) ≤ h x) ↔
      (∃ x ∈ S, z + B (x - q) ≤ h x) ∨ (∃ x ∈ J, z + B (x - q) ≤ h x) := by
    simp only [Finset.mem_union, or_and_right, exists_or]
  have ha :
      (∀ x ∈ S, h x < z + B (x - q)) ↔ ¬ (∃ x ∈ S, z + B (x - q) ≤ h x) := by
    simp only [not_exists, not_and, not_le]
  have hl : q - (L : ℝ) - q = -(L : ℝ) := by ring
  have hr : q + 1 - q = 1 := by ring
  unfold cellPathHit rightCellIntegrand
  simp only [he, hu, ha, hl, hr]
  by_cases hs : ∃ x ∈ S, z + B (x - q) ≤ h x
  · simp [hs]
  · by_cases hj : ∃ x ∈ J, z + B (x - q) ≤ h x
    · simp only [hs, hj, false_or, not_false_eq_true, and_self, ite_true, ite_false, sub_zero]
      congr 1
      ring
    · simp [hs, hj]

private theorem cellPathHit_phase (h : ℝ → ℝ) (K : Finset ℝ) (q : ℝ) (L : ℝ≥0)
    (lam mu : RightHalfPlane) (z : ℝ) (B : C(ℝ, ℝ)) :
    cellPathHit h K q (q - L) (q + 1) lam mu
      (((q - L : ℝ) : ℂ) * (lam : ℂ) ^ 2 - ((q + 1 : ℝ) : ℂ) * (mu : ℂ) ^ 2) z B =
      Complex.exp (q * ((lam : ℂ) ^ 2 - (mu : ℂ) ^ 2)) *
        cellPathHit h K q (q - L) (q + 1) lam mu
          (-(L : ℝ) * (lam : ℂ) ^ 2 - (mu : ℂ) ^ 2) z B := by
  classical
  unfold cellPathHit
  split_ifs
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [mul_zero]

theorem gridBarrierTransform_add_right_cell (h : ℝ → ℝ) (q : ℝ) (L : ℝ≥0)
    (hq : 0 ≤ q) (hL : q ≤ L) (S J : Finset ℝ)
    (hS : ∀ x ∈ S, x ∈ Icc (q - (L : ℝ)) q) (hJ : ∀ x ∈ J, x ∈ Ioc q (q + 1))
    (lam mu : RightHalfPlane) :
    let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
    let F := rightCellIntegrand h S J q L lam mu
    (∀ z, Integrable (F z) W) ∧
    Integrable (fun p : ℝ × C(ℝ, ℝ) => F p.1 p.2) (volume.prod W) ∧
    gridBarrierTransform h (S ∪ J) lam mu - gridBarrierTransform h S lam mu =
      Complex.exp (q * ((lam : ℂ) ^ 2 - (mu : ℂ) ^ 2)) *
        ∫ z : ℝ, ∫ B, F z B ∂W := by
  classical
  dsimp only
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let F := rightCellIntegrand h S J q L lam mu
  let c : ℂ := -(L : ℝ) * (lam : ℂ) ^ 2 - (mu : ℂ) ^ 2
  let G (K : Finset ℝ) := cellPathHit h K q (q - L) (q + 1) lam mu c
  have hG (K : Finset ℝ) := integrable_cellPathHit h K q (q - L) (q + 1) lam mu c
  have hF (z : ℝ) (B : C(ℝ, ℝ)) : G (S ∪ J) z B - G S z B = F z B :=
    rightCell_sub_hit h S J q L lam mu z B
  refine ⟨fun z => (((hG _).1 z).sub ((hG S).1 z)).congr (Eventually.of_forall (hF z)),
    (((hG _).2).sub (hG S).2).congr (Eventually.of_forall fun p => hF p.1 p.2), ?_⟩
  let Q := insert (q - (L : ℝ)) (insert (q + 1) (insert 0 (insert q (S ∪ J))))
  let l : Q := ⟨q - L, Finset.mem_insert_self _ _⟩
  let r : Q := ⟨q + 1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hu : S ∪ J ⊆ Q := by
    intro x hx
    dsimp only [Q]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
  have hb (x : ℝ) (hx : x ∈ S ∪ J) : l.val ≤ x ∧ x ≤ r.val := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨(hS x hx).1, (hS x hx).2.trans (le_add_of_nonneg_right zero_le_one)⟩
    · exact ⟨(sub_le_self q L.coe_nonneg).trans (hJ x hx).1.le, (hJ x hx).2⟩
  let phase := Complex.exp (q * ((lam : ℂ) ^ 2 - (mu : ℂ) ^ 2))
  have ht (K : Finset ℝ) (hk : K ⊆ S ∪ J) :
      gridBarrierTransform h K lam mu = phase * ∫ z : ℝ, ∫ B, G K z B ∂W := by
    rw [gridBarrierTransform_eq_cellTerminal h (hk.trans hu) l r (sub_nonpos.mpr hL)
      (hq.trans (le_add_of_nonneg_right zero_le_one)) (fun x hx => hb x (hk hx)) q lam mu,
      integral_cellGridHit]
    change (∫ z : ℝ, ∫ B : C(ℝ, ℝ),
      cellPathHit h K q (q - L) (q + 1) lam mu
        (((q - L : ℝ) : ℂ) * (lam : ℂ) ^ 2 - ((q + 1 : ℝ) : ℂ) * (mu : ℂ) ^ 2) z B ∂W) = _
    simp_rw [cellPathHit_phase, integral_const_mul]
    rfl
  have hi (K : Finset ℝ) : Integrable (fun z : ℝ => ∫ B, G K z B ∂W) volume :=
    (hG K).2.integral_prod_left
  rw [ht _ (fun _ hx => hx), ht _ Finset.subset_union_left, ← mul_sub,
    ← integral_sub (hi (S ∪ J)) (hi S)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_sub ((hG (S ∪ J)).1 z) ((hG S).1 z)]
  exact integral_congr_ae (Eventually.of_forall (hF z))

end FPPFluctuations.Landscape.Transition
