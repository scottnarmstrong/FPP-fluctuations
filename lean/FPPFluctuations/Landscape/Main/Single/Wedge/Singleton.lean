module

public import FPPFluctuations.Landscape.Main.Single.Test.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge

/-! Gaussian evaluation of the singleton hitting transform (ls:258). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem singleton_height_sup (B : C(ℝ, ℝ)) (l m u v : ℝ) :
    (⨆ x, restrictBarrier {u} (fun _ => (v : EReal)) x -
      (outwardPath B l m x : EReal)) = ((v - outwardPath B l m u : ℝ) : EReal) := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro x
    by_cases hx : x = u
    · subst x
      simp [restrictBarrier, EReal.coe_sub]
    · simp [restrictBarrier, hx, sub_eq_add_neg, EReal.bot_add]
  · simpa [restrictBarrier, EReal.coe_sub] using
      (le_iSup (fun x => restrictBarrier {u} (fun _ => (v : EReal)) x -
        (outwardPath B l m x : EReal)) u)

private theorem singleton_eval_law (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (u : ℝ) :
    HasLaw (fun B : C(ℝ, ℝ) => B u) (gaussianReal 0 (2 * Real.toNNReal |u|))
      (W : Measure C(ℝ, ℝ)) := by
  have h := Brownian.hasLaw_increment ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) 0 u
  have he : (fun B : C(ℝ, ℝ) => B u) =ᵐ[(W : Measure C(ℝ, ℝ))]
      (fun B => B u - B 0) := by
    filter_upwards [hW.1] with B hB
    rw [hB, sub_zero]
  simpa only [zero_mul, sub_zero] using h.congr he

theorem singleTest_singleton_height (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (lam mu : Set.Ioi (0 : ℝ)) (u v : ℝ) :
    singleTest W lam mu (restrictBarrier {u} (fun _ => (v : EReal))) =
      ENNReal.ofReal (Real.exp (((lam : ℝ) + mu) * v + u * ((lam : ℝ) ^ 2 - (mu : ℝ) ^ 2)) /
        ((lam : ℝ) + mu)) := by
  let a := (lam : ℝ) + mu
  let D := 2 * (lam : ℝ) * max (-u) 0 + 2 * (mu : ℝ) * max u 0
  have ha : 0 < a := add_pos lam.property mu.property
  have hlaw := singleton_eval_law W hW u
  have hmgf := mgf_gaussianReal hlaw (-a)
  have hc : ((2 * Real.toNNReal |u| : ℝ≥0) : ℝ) = 2 * |u| := by
    push_cast
    rw [Real.coe_toNNReal _ (abs_nonneg _)]
  rw [hc, zero_mul, zero_add, show 2 * |u| * (-a) ^ 2 / 2 = |u| * a ^ 2 by ring] at hmgf
  have hsplit (B : C(ℝ, ℝ)) : a * (v - outwardPath B lam mu u) =
      a * (v - D) + (-a) * B u := by
    unfold outwardPath
    dsimp [D]
    ring
  have hnorm : a * (v - D) + |u| * a ^ 2 =
      a * v + u * ((lam : ℝ) ^ 2 - (mu : ℝ) ^ 2) := by
    rcases le_total u 0 with hu | hu
    · simp only [D, a, max_eq_left (neg_nonneg.mpr hu), max_eq_right hu, abs_of_nonpos hu]
      ring
    · simp only [D, a, max_eq_right (neg_nonpos.mpr hu), max_eq_left hu, abs_of_nonneg hu]
      ring
  have hInt : Integrable (fun B : C(ℝ, ℝ) => Real.exp ((-a) * B u))
      (W : Measure C(ℝ, ℝ)) :=
    hlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal (-a))
  unfold singleTest
  change (ENNReal.ofReal a)⁻¹ * (∫⁻ B, EReal.exp ((a : EReal) *
    (⨆ x, restrictBarrier {u} (fun _ => (v : EReal)) x -
      (outwardPath B lam mu x : EReal))) ∂(W : Measure C(ℝ, ℝ))) = _
  have hexp (B : C(ℝ, ℝ)) : ENNReal.ofReal (Real.exp (a * (v - outwardPath B lam mu u))) =
      ENNReal.ofReal (Real.exp (a * (v - D))) * ENNReal.ofReal (Real.exp ((-a) * B u)) := by
    rw [hsplit, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos (a * (v - D))).le]
  simp_rw [singleton_height_sup, ← EReal.coe_mul, EReal.exp_coe, hexp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun B => (Real.exp_pos ((-a) * B u)).le)]
  change (ENNReal.ofReal a)⁻¹ *
    (ENNReal.ofReal (Real.exp (a * (v - D))) *
      ENNReal.ofReal (mgf (fun B : C(ℝ, ℝ) => B u) (W : Measure C(ℝ, ℝ)) (-a))) = _
  rw [hmgf, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hnorm,
    ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv, mul_comm]

end FPPFluctuations.Landscape.Single
