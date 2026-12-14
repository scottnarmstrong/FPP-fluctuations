module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Continuity from compact-window comparisons and the uniform Gaussian remainder (ls:259–264). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem restricted_test_le_exp_mul (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) (S : Set ℝ) (h g : Barrier) (ε : ℝ)
    (hε : ∀ x ∈ S, h x ≤ g x + (ε : EReal)) :
    singleTest W lam mu (restrictBarrier S h) ≤
      ENNReal.ofReal (Real.exp (((lam : ℝ) + mu) * ε)) *
        singleTest W lam mu (restrictBarrier S g) := by
  classical
  let a := (lam : ℝ) + mu
  have ha : 0 ≤ (a : EReal) := EReal.coe_nonneg.mpr (add_pos lam.property mu.property).le
  let U (f : Barrier) (B : C(ℝ, ℝ)) :=
    ⨆ x, restrictBarrier S f x - (outwardPath B lam mu x : EReal)
  let e := ENNReal.ofReal (Real.exp (a * ε))
  let k := (ENNReal.ofReal a)⁻¹
  have hpoint (B : C(ℝ, ℝ)) : U h B ≤ U g B + (ε : EReal) := by
    apply iSup_le
    intro x
    by_cases hx : x ∈ S
    · let r : EReal := outwardPath B lam mu x
      have hshift : h x - r ≤ (g x - r) + (ε : EReal) := by
        simp only [sub_eq_add_neg]
        rw [add_right_comm (g x) (-r) (ε : EReal)]
        exact add_le_add_left (hε x hx) (-r)
      rw [restrictBarrier, ite_eq_left hx]
      refine hshift.trans (add_le_add_left ?_ _)
      have hle := le_iSup (fun x => restrictBarrier S g x - (outwardPath B lam mu x : EReal)) x
      rwa [restrictBarrier, ite_eq_left hx] at hle
    · rw [restrictBarrier, ite_eq_right hx, EReal.bot_sub]
      exact bot_le
  have hexp (B : C(ℝ, ℝ)) :
      EReal.exp ((a : EReal) * U h B) ≤ e * EReal.exp ((a : EReal) * U g B) := by
    refine (EReal.exp_monotone (mul_le_mul_of_nonneg_left (hpoint B) ha)).trans_eq ?_
    rw [EReal.left_distrib_of_nonneg_of_ne_top ha (EReal.coe_ne_top a), EReal.exp_add,
      ← EReal.coe_mul, EReal.exp_coe, mul_comm]
  change k * (∫⁻ B, EReal.exp ((a : EReal) * U h B) ∂(W : Measure C(ℝ, ℝ))) ≤
    e * (k * (∫⁻ B, EReal.exp ((a : EReal) * U g B) ∂(W : Measure C(ℝ, ℝ))))
  refine (mul_le_mul_right (lintegral_mono hexp) k).trans_eq ?_
  have hefin : e ≠ ∞ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' e (fun B => EReal.exp ((a : EReal) * U g B)) hefin]
  ac_rfl

/-- Compact-window comparisons suffice along any filter with a common upper parabola. -/
theorem tendsto_singleTest_of_barrier_comparison {ι : Type*} {l : Filter ι}
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (lam mu : Set.Ioi (0 : ℝ)) (h : ι → Barrier) (g : Barrier) (b M : ℝ) (hb : 0 < b)
    (hh : ∀ i x, h i x ≤ ((M - b * x ^ 2 : ℝ) : EReal))
    (hg : ∀ x : ℝ, g x ≤ ((M - b * x ^ 2 : ℝ) : EReal))
    (hconv : ∀ L > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ Icc (-L) L,
      h i x ≤ g x + (ε : EReal) ∧ g x ≤ h i x + (ε : EReal)) :
    Tendsto (fun i => singleTest W lam mu (h i)) l (𝓝 (singleTest W lam mu g)) := by
  obtain ⟨c, C, hc, hC, htail⟩ := singleTest_tail W hW lam mu b hb
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let K := C * Real.exp (a * M)
  have hK : 0 < K := mul_pos hC (Real.exp_pos _)
  let Z := singleTest W lam mu
  have hn (i : ι) : Z (h i) ≤ ENNReal.ofReal K := (htail M (h i) (hh i)).1
  have hgn : Z g ≤ ENNReal.ofReal K := (htail M g hg).1
  have hfin (i : ι) : Z (h i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hn i)
  have hgfin : Z g ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgn
  apply (ENNReal.tendsto_toReal_iff hfin hgfin).mp
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let R (L : ℝ) := C * Real.exp (a * M - c * L ^ 2)
  have hR (L : ℝ) : 0 ≤ R L := mul_nonneg hC.le (Real.exp_nonneg _)
  have hdecay : Tendsto R atTop (𝓝 0) := by
    have hpow : Tendsto (fun L : ℝ => -(c * L ^ 2)) atTop atBot := by
      simpa only [neg_mul] using
        tendsto_neg_const_mul_pow_atTop (n := 2) (by decide) (neg_neg_of_pos hc)
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (a * M) hpow)
    simpa only [R, sub_eq_add_neg, Function.comp_apply, mul_zero] using hexp.const_mul C
  have hL' := (eventually_gt_atTop (0 : ℝ)).and (hdecay.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨L, hL, hRL⟩ := hL'.exists
  let ε := Real.log (1 + δ / (2 * K)) / a
  have hratio : 0 < δ / (2 * K) := div_pos hδ (mul_pos (by norm_num) hK)
  have hε : 0 < ε := div_pos (Real.log_pos (lt_add_of_pos_right _ hratio)) ha
  have he : Real.exp (a * ε) = 1 + δ / (2 * K) := by
    rw [show a * ε = Real.log (1 + δ / (2 * K)) by
      dsimp only [ε]
      rw [mul_div_cancel₀ _ ha.ne'], Real.exp_log (by linarith only [hratio])]
  have hgap : (Real.exp (a * ε) - 1) * K = δ / 2 := by
    rw [he, add_sub_cancel_left]
    field_simp [hK.ne']
  have hep : 0 ≤ Real.exp (a * ε) - 1 := by rw [he, add_sub_cancel_left]; exact hratio.le
  let S := Icc (-L) L
  have compare (p q : Barrier)
      (hp : ∀ x, p x ≤ ((M - b * x ^ 2 : ℝ) : EReal))
      (hq : ∀ x, q x ≤ ((M - b * x ^ 2 : ℝ) : EReal))
      (hpq : ∀ x ∈ S, p x ≤ q x + (ε : EReal)) :
      (Z p).toReal - (Z q).toReal < δ := by
    have hshort := ((htail M p hp).2 L hL.le).2
    have hcompare := restricted_test_le_exp_mul W lam mu S p q ε hpq
    have hqFull := htail M q hq
    have hqshort := (hqFull.2 L hL.le).1
    have hbound : Z p ≤ ENNReal.ofReal (Real.exp (a * ε)) * Z q + ENNReal.ofReal (R L) :=
      hshort.trans (add_le_add_left (hcompare.trans (mul_le_mul_right hqshort _)) _)
    have hqfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqFull.1
    have hprod : ENNReal.ofReal (Real.exp (a * ε)) * Z q ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqfin
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hprod, ENNReal.ofReal_ne_top⟩) hbound
    rw [ENNReal.toReal_add hprod ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (hR L)] at hreal
    have hqK := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hqFull.1).trans_eq
      (ENNReal.toReal_ofReal hK.le)
    have hdiff := (mul_le_mul_of_nonneg_left hqK hep).trans_eq hgap
    rw [sub_mul, one_mul] at hdiff
    linarith only [hreal, hdiff, hRL]
  filter_upwards [hconv L hL ε hε] with i hi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [compare g (h i) hg (hh i) (fun x hx => (hi x hx).2)],
    compare (h i) g (hh i) hg (fun x hx => (hi x hx).1)⟩

theorem tendsto_singleTest_of_locally_uniform_barrier
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (lam mu : Set.Ioi (0 : ℝ)) (h : ℕ → Barrier) (g : Barrier) (b M : ℝ) (hb : 0 < b)
    (hh : ∀ n x, h n x ≤ ((M - b * x ^ 2 : ℝ) : EReal))
    (hg : ∀ x : ℝ, g x ≤ ((M - b * x ^ 2 : ℝ) : EReal))
    (hconv : ∀ L > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (-L) L,
      h n x ≤ g x + (ε : EReal) ∧ g x ≤ h n x + (ε : EReal)) :
    Tendsto (fun n => singleTest W lam mu (h n)) atTop (𝓝 (singleTest W lam mu g)) :=
  tendsto_singleTest_of_barrier_comparison W hW lam mu h g b M hb hh hg hconv

end FPPFluctuations.Landscape.Single
