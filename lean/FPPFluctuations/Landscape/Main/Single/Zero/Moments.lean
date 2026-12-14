module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Markov.Defs
import FPPFluctuations.Landscape.Main.Single.Test.Measurable
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail

/-! A common moment bound for the discounted test, including its initial value (ls:391). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem measurable_singleTestProcess_borel (W : ProbabilityMeasure C(ℝ, ℝ))
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) :
    Measurable (singleTestProcess W f lam mu t) := by
  by_cases ht : 0 < (t : ℝ)
  · let c := ENNReal.ofReal (Real.exp (-(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3))
    have heq : singleTestProcess W f lam mu t =
        fun K => c * singleTest W lam mu (forwardAction K 0 t ht (wedgeBarrier f)) := by
      funext K
      rw [singleTestProcess, singleWedgeEvolution, dite_eq_left ht]
      exact congrArg (fun h => c * singleTest W lam mu h)
        (funext fun y => (forwardAction_wedgeBarrier K f 0 t ht y).symm)
    rw [heq]
    exact measurable_const.mul (measurable_singleTest_forwardAction W lam mu 0 t ht _)
  · have hz : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (not_lt.mp ht) t.coe_nonneg)
    subst t
    have heq : singleTestProcess W f lam mu 0 = fun _ => singleTest W lam mu (wedgeBarrier f) :=
      funext fun K => by simp [singleTestProcess, singleWedgeEvolution]
    rw [heq]
    exact measurable_const

/-- A single measurable envelope bounds every test up to time T and has all positive moments. -/
theorem exists_singleTestProcess_moment_envelope (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (T : ℝ) (hT : 0 < T) :
    ∃ G : Field → ℝ, Measurable G ∧ (∀ K, 0 ≤ G K) ∧
      (∀ p > (0 : ℝ), Integrable (fun K => G K ^ p) (μ : Measure Field)) ∧
      ∀ᵐ K ∂(μ : Measure Field), ∀ t : ℝ≥0, (t : ℝ) ≤ T →
        singleTestProcess W f lam mu t K ≤ ENNReal.ofReal (G K) := by
  obtain ⟨M, b, hb, hf⟩ := (wedgeBarrier_parabolic f).2.2
  obtain ⟨b', C, hb', hC, V, hV, hVnonneg, hmoment, hevent⟩ :=
    exists_single_output_envelope μ hμ b T hb hT
  let d := min b b'
  obtain ⟨_, D, _, hD, htest⟩ := singleTest_tail W hW lam mu d (lt_min hb hb')
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let G (K : Field) := D * Real.exp (a * (M + C * (1 + V K)))
  refine ⟨G, ?_, fun _ => mul_nonneg hD.le (Real.exp_nonneg _), ?_, ?_⟩
  · exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.add
        (measurable_const.mul (measurable_const.add hV))))).const_mul D
  · intro p hp
    have h := (hmoment (a * C * p) (mul_pos (mul_pos ha hC) hp)).const_mul
      (D ^ p * Real.exp (a * (M + C) * p))
    refine h.congr (ae_of_all _ fun K => ?_)
    change D ^ p * Real.exp (a * (M + C) * p) * Real.exp (a * C * p * V K) = G K ^ p
    dsimp only [G]
    rw [Real.mul_rpow hD.le (Real.exp_nonneg _), ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · filter_upwards [hevent] with K hK
    intro t htT
    have hbound (y : ℝ) :
        singleWedgeEvolution f t K y ≤ ((M + C * (1 + V K) - d * y ^ 2 : ℝ) : EReal) := by
      by_cases ht : 0 < (t : ℝ)
      · rw [singleWedgeEvolution, dite_eq_left ht, ← forwardAction_wedgeBarrier]
        exact (hK t ht htT _ M hf y).trans (EReal.coe_le_coe
          (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right b b') (sq_nonneg y)) _))
      · rw [singleWedgeEvolution, dite_eq_right ht]
        apply (hf y).trans
        apply EReal.coe_le_coe
        have hcurv := mul_le_mul_of_nonneg_right (min_le_left b b') (sq_nonneg y)
        have hheight : 0 ≤ C * (1 + V K) :=
          mul_nonneg hC.le (add_nonneg zero_le_one (hVnonneg K))
        linarith only [hcurv, hheight]
    have hdiscount :
        ENNReal.ofReal (Real.exp (-(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by
        have h : 0 ≤ (lam : ℝ) ^ 3 + (mu : ℝ) ^ 3 :=
          add_nonneg (pow_nonneg lam.property.le _) (pow_nonneg mu.property.le _)
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr t.coe_nonneg) h) (by norm_num)))
    unfold singleTestProcess
    refine (mul_le_mul_left hdiscount (singleTest W lam mu _)).trans ?_
    rw [one_mul]
    exact (htest _ _ hbound).1

end FPPFluctuations.Landscape.Single
