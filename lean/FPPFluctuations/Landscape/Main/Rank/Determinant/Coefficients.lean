module

public import FPPFluctuations.Landscape.Main.Rank.Expand.Swap
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import FPPFluctuations.Landscape.Main.Rank.Detalg.Bounds
import FPPFluctuations.Landscape.Main.Rank.Detalg.Cofactor
import FPPFluctuations.Landscape.Main.Rank.Determinant.Oscillation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Continuity and moment bounds for determinant coefficients, and predictable
cancellation of the linear terms (ls:618). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
theorem rank_det_pairCoeff_continuous {k : ℕ} (i k' j l : Fin k) :
    Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => rankDetPairCoeff A i k' j l) := by
  unfold rankDetPairCoeff
  fun_prop

omit [MeasurableSpace Ω] in
theorem rank_det_pairCoeff_abs_le {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : ∀ i j, |A i j| ≤ R)
    (i k' j l : Fin k) :
    |rankDetPairCoeff A i k' j l| ≤ (k.factorial : ℝ) * R ^ k := by
  classical
  unfold rankDetPairCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), R ^ k := by
      refine (Finset.sum_le_sum fun σ _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => pow_nonneg (zero_le_one.trans hR) _))
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
      calc
          _ ≤ ∏ _a ∈ Finset.univ.filter (fun a : Fin k => a ≠ j ∧ a ≠ l), R :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun a _ => hA (σ a) a)
          _ ≤ R ^ k := by
            rw [Finset.prod_const]
            apply pow_le_pow_right₀ hR
            simpa only [Finset.card_univ, Fintype.card_fin] using
              Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun a => a ≠ j ∧ a ≠ l)
    _ = _ := by simp [Fintype.card_perm]

/-- Matrix determinantal polynomials with an entry envelope have finite moments. -/
theorem rank_det_eval_memLp [IsFiniteMeasure P] {k : ℕ} {A : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hm : ∀ i j, AEMeasurable (fun w => A w i j) P) {R : Ω → ℝ}
    (hR : ∀ w, 0 ≤ R w) (hb : ∀ w i j, |A w i j| ≤ R w)
    (hRm : ∀ r : ℝ≥0∞, r < ∞ → MemLp R r P) {r : ℝ≥0∞} (hr : r < ∞) :
    MemLp (fun w => (A w).det) r P := by
  have ha : AEMeasurable A P := AEMeasurable.of_eval fun i => AEMeasurable.of_eval (hm i)
  have hc : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := continuous_id.matrix_det
  have hB := ((rank_det_envelope_pow hR hRm k hr).const_mul ((Real.sqrt (k : ℝ)) ^ k))
  refine hB.mono' (hc.measurable.comp_aemeasurable ha).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, ← mul_pow]
  simpa only [ciSup_const] using rank_det_iSup_abs_le (fun _ : Unit => A w) (R w) (hR w)
    (fun _ => hb w)

/-- Conditioning a predictable coefficient times a martingale increment gives zero on
every event in the left-endpoint sigma algebra. -/
theorem rank_det_setIntegral_predictable_mul [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) {s t : ℝ≥0} (hst : s ≤ t)
    {c : Ω → ℝ} (hc : StronglyMeasurable[ℱ s] c)
    (hprod : Integrable (fun w => c w * (X t w - X s w)) P)
    {F : Set Ω} (hF : MeasurableSet[ℱ s] F) :
    ∫ w in F, c w * (X t w - X s w) ∂P = 0 := by
  have hinc : Integrable (X t - X s) P := (hX.integrable t).sub (hX.integrable s)
  change Integrable (c * (X t - X s)) P at hprod
  have hz : P[X t - X s | ℱ s] =ᵐ[P] 0 := by
    refine (condExp_sub (hX.integrable t) (hX.integrable s) _).trans ?_
    filter_upwards [hX.condExp_ae_eq hst, hX.condExp_ae_eq (le_refl s)] with w ht hs
    simp [Pi.sub_apply, ht, hs]
  calc
    _ = ∫ w in F, (P[c * (X t - X s) | ℱ s]) w ∂P :=
      (setIntegral_condExp (ℱ.le s) hprod hF).symm
    _ = ∫ w in F, (0 : ℝ) ∂P := by
      apply integral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hc hprod hinc, hz] with w hw hzw
      rw [hw, Pi.mul_apply, hzw, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero Ω ℝ

end FPPFluctuations.Landscape.Rank
