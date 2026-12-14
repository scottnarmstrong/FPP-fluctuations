module

public import FPPFluctuations.Landscape.Main.Rank.Determinant.Remainder
public import FPPFluctuations.Landscape.Main.Rank.Expand.Swap
import FPPFluctuations.Landscape.Main.Rank.Determinant.Coefficients
import FPPFluctuations.Landscape.Main.Rank.Detalg.Cofactor
import FPPFluctuations.Landscape.Main.Rank.Expand.Expansion
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Conditional integrals on a single cell of the determinant expansion (ls:618). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {k : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ}

/-- The quadratic contribution for one pair of rows and columns on a cell. -/
noncomputable def rankDetWeight (M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ)
    (i k' j l : Fin k) (s t : ℝ≥0) (w : Ω) : ℝ :=
  rankDetPairCoeff (M s w) i k' j l *
    ((M t w i j - M s w i j) * (M t w k' l - M s w k' l) -
      (M t w i l - M s w i l) * (M t w k' j - M s w k' j))

/-- On a past event the linear part of the one-cell determinant increment has zero integral. -/
theorem rank_det_cell_setIntegral [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hm : ∀ i j, Martingale (fun t w => M t w i j) ℱ P)
    {R : Ω → ℝ} (hR : ∀ w, 1 ≤ R w) (hRm : ∀ r : ℝ≥0∞, r < ∞ → MemLp R r P)
    {a s t : ℝ≥0} (has : a ≤ s) (hst : s ≤ t)
    (hRs : ∀ w i j, |M s w i j| ≤ R w) (hRt : ∀ w i j, |M t w i j| ≤ R w)
    (hWi : ∀ i k' j l, Integrable (rankDetWeight M i k' j l s t) P)
    (hHi : Integrable (fun w => rankDetHigher (M s w) (M t w - M s w)) P)
    (F : Set Ω) (hF : MeasurableSet[ℱ a] F) :
      ∫ w in F, (M t w).det - (M s w).det ∂P =
        (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l => j < l),
          ∑ i : Fin k, ∑ k' ∈ Finset.univ.filter (fun k' => i < k'),
            ∫ w in F, rankDetWeight M i k' j l s t w ∂P) +
          ∫ w in F, rankDetHigher (M s w) (M t w - M s w) ∂P := by
    classical
    let D (s t : ℝ≥0) (w : Ω) := M t w - M s w
    have hR0 (w : Ω) := zero_le_one.trans (hR w)
    have hEm (u : ℝ≥0) (i j : Fin k) := (hm i j).integrable u |>.aemeasurable
    have hMr (u : ℝ≥0) (hbound : ∀ w i j, |M u w i j| ≤ R w)
        (i j : Fin k) : MemLp (fun w => M u w i j) 2 P :=
      (hRm 2 (by norm_num)).mono' (hEm u i j).aestronglyMeasurable
        (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hbound w i j)
    let L (i j : Fin k) (w : Ω) := (M s w).adjugate j i * D s t w i j
    have hL (i j : Fin k) : Integrable (L i j) P := by
      have hp : MemLp (fun w => (M s w).adjugate j i) 2 P := by
        simp only [Matrix.adjugate_apply]
        refine rank_det_eval_memLp (R := R) ?_ hR0 ?_ hRm (by norm_num)
        · intro u v
          by_cases hu : u = i
          · simp only [hu, Matrix.updateRow_self]
            exact aemeasurable_const
          · simpa only [Matrix.updateRow_ne hu] using hEm s u v
        · intro w u v
          by_cases hu : u = i
          · rw [hu, Matrix.updateRow_self]
            by_cases hv : v = j
            · simpa [hv] using hR w
            · simpa [Pi.single_eq_of_ne hv] using hR0 w
          · simpa only [Matrix.updateRow_ne hu] using hRs w u v
      exact rank_square_integrable_mul hp ((hMr t hRt i j).sub
        (hMr s hRs i j))
    have hL0 (i j : Fin k) : ∫ w in F, L i j w ∂P = 0 := by
      have hadj : StronglyMeasurable[ℱ s] (fun w => (M s w).adjugate j i) := by
        have hmat : Measurable[ℱ s] (fun w => (M s w).updateRow i (Pi.single j 1)) := by
          refine @Measurable.of_eval_matrix _ _ _ _ Ω (ℱ s) _ fun u v => ?_
          by_cases hu : u = i
          · simp only [hu, Matrix.updateRow_self]
            exact measurable_const
          · simpa only [Matrix.updateRow_ne hu] using (hm u v).stronglyMeasurable s |>.measurable
        have hDet : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) :=
          continuous_id.matrix_det
        simpa only [Matrix.adjugate_apply, Function.comp_def] using
          (hDet.measurable.comp hmat).stronglyMeasurable
      exact rank_det_setIntegral_predictable_mul (hm i j) hst hadj (hL i j) (ℱ.mono has _ hF)
    have hexpand (w : Ω) : (M t w).det - (M s w).det =
        (∑ j, ∑ i, L i j w) +
        (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l => j < l),
          ∑ i : Fin k, ∑ k' ∈ Finset.univ.filter (fun k' => i < k'), rankDetWeight M i k' j l s t w) +
        rankDetHigher (M s w) (D s t w) := by
      simpa only [rank_det_mixed_singleton_eq_sum_cofactor, D, add_sub_cancel,
        rankDetHigher, rankDetWeight, L, Matrix.sub_apply] using
        rank_det_increment_expansion (M s w) (D s t w)
    simp_rw [hexpand]
    have hLI := integrable_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ (fun i _ => (hL i j).integrableOn (s := F)))
    have hWI := integrable_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum (Finset.univ.filter (fun l => j < l)) (fun l _ =>
        integrable_finsetSum Finset.univ (fun i _ =>
          integrable_finsetSum (Finset.univ.filter (fun k' => i < k')) (fun k' _ =>
            (hWi i k' j l).integrableOn (s := F)))))
    have hAdd := integral_add (hLI.add hWI) hHi.integrableOn
    simp only [Pi.add_apply] at hAdd
    change (∫ w in F, _ + rankDetHigher (M s w) (M t w - M s w) ∂P) = _
    rw [hAdd, integral_add hLI hWI]
    have hlin : (∫ w in F, ∑ j : Fin k, ∑ i : Fin k, L i j w ∂P) = 0 := by
      rw [integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun i _ => (hL i j).integrableOn (s := F)))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_finsetSum _ (fun i _ => (hL i j).integrableOn (s := F))]
      exact Finset.sum_eq_zero fun i _ => hL0 i j
    rw [hlin, zero_add]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ =>
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k' _ =>
        (hWi i k' j l).integrableOn (s := F)))))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun k' _ => (hWi i k' j l).integrableOn (s := F))))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k' _ =>
      (hWi i k' j l).integrableOn (s := F)))]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum _ fun k' _ => (hWi i k' j l).integrableOn
end FPPFluctuations.Landscape.Rank
