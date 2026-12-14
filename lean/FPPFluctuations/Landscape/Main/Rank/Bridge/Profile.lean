module

public import FPPFluctuations.Frozen.Landscape.Defs.HolderNorm
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
public import FPPFluctuations.Landscape.Main.Single.Class.Defs
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas

/-! The continuous and forward-step tests (ls:252–264, 533–536), and the amplitude conversion
for the spatial Hölder classes (ls:244–249). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

/-- The spatial Hölder class with a real amplitude (ls:245–249). -/
def rankBarrierClass (A γ m : ℝ) : Set C(ℝ, ℝ) :=
  {h | (∀ x, h x ≤ A - x ^ 2 / A) ∧
    ∀ k : ℤ, holderNorm γ k h ≤ ENNReal.ofReal (A * (1 + |(k : ℝ)|) ^ m)}

/-- The Brownian transform on a continuous profile (ls:252–257). -/
noncomputable def rankProfileTest (lam nu : PositiveParameter) (h : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (lam.1 + nu.1)) *
    ∫⁻ B, ⨆ x : ℝ, rankPayoff lam nu (h x) x B ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

/-- The Brownian transform after forward evolution over one time slab (ls:533–536). -/
noncomputable def rankStepTest (lam nu : PositiveParameter) (h : C(ℝ, ℝ)) (t : ℝ)
    (ht : 0 < t) (K : Field) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (lam.1 + nu.1)) *
    ∫⁻ B, ⨆ y : ℝ, ⨆ x : ℝ, rankPayoff lam nu (h x + fieldAt K 0 t ht x y) y B
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

theorem rankBarrierClass_eq_holderClass (A : Set.Ici (1 : ℝ)) (γ m : ℝ) :
    rankBarrierClass (A : ℝ) γ m = Single.holderClass A γ m :=
  rfl

private theorem rank_exp_mul_iSup {ι : Type*} (a : ℝ) (ha : 0 < a) (f : ι → EReal) :
    EReal.exp ((a : EReal) * ⨆ i, f i) = ⨆ i, EReal.exp ((a : EReal) * f i) := by
  have hn : (a : EReal) ≠ 0 := (EReal.coe_pos.mpr ha).ne'
  have hc : Continuous (fun r : EReal => (a : EReal) * r) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    exact (EReal.continuousAt_mul (p := ((a : EReal), r)) (.inl hn) (.inl hn)
      (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  exact Monotone.map_iSup_of_continuousAt (EReal.expOrderIso.continuous.comp hc).continuousAt
    (EReal.exp_monotone.comp fun _ _ hle => mul_le_mul_of_nonneg_left hle
      (EReal.coe_nonneg.mpr ha.le)) (by simp [EReal.coe_mul_bot_of_pos ha])

private theorem rank_iSup_sub_coe {ι : Type*} (b : ℝ) (f : ι → EReal) :
    (⨆ i, f i) - (b : EReal) = ⨆ i, f i - (b : EReal) := by
  simp only [sub_eq_add_neg, ← EReal.coe_neg]
  refine Monotone.map_iSup_of_continuousAt (f := fun r : EReal => r + ((-b : ℝ) : EReal))
    ?_ (fun _ _ h => add_le_add_left h _) (EReal.bot_add _)
  exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
    (continuous_id.prodMk continuous_const).continuousAt

/-- Normalize the extended-real test with the exponential inside the spatial supremum. -/
theorem rank_singleTest_eq_lintegral_exp (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam nu : PositiveParameter) (h : Single.Barrier) :
    Single.singleTest W lam nu h = ENNReal.ofReal (1 / (lam.1 + nu.1)) *
      ∫⁻ B, ⨆ x : ℝ, EReal.exp (((lam.1 + nu.1 : ℝ) : EReal) *
        (h x - (Single.outwardPath B lam nu x : EReal))) ∂(W : Measure C(ℝ, ℝ)) := by
  have ha := add_pos lam.property nu.property
  simp only [Single.singleTest, one_div, ENNReal.ofReal_inv_of_pos ha, rank_exp_mul_iSup _ ha]

/-- At a real height the extended-real integrand gives the site payoff. -/
theorem rank_ereal_exp_eq_payoff (lam nu : PositiveParameter) (v x : ℝ) (B : C(ℝ, ℝ)) :
    EReal.exp (((lam.1 + nu.1 : ℝ) : EReal) *
      ((v : EReal) - (Single.outwardPath B lam nu x : EReal))) = rankPayoff lam nu v x B := by
  rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.exp_coe, rankPayoff]
  congr 3
  unfold Single.outwardPath
  ring

/-- Restricting the extended-real barrier to a grid recovers the grid test, also on the empty grid. -/
theorem rank_gridTest_eq_singleTest_on_sites (lam nu : PositiveParameter) (J : Finset ℝ)
    (g : J → ℝ) [DecidablePred (fun x : ℝ => x ∈ J)] :
    rankGridTest lam nu J g = Single.singleTest (Brownian.brownianLaw 2 0) lam nu
      (fun x => if hx : x ∈ J then (g ⟨x, hx⟩ : EReal) else ⊥) := by
  rw [rankGridTest, rank_singleTest_eq_lintegral_exp]
  congr 1
  apply lintegral_congr
  intro B
  apply le_antisymm
  · refine iSup_le fun x => le_iSup_of_le (x : ℝ) ?_
    rw [dite_eq_left x.property, rank_ereal_exp_eq_payoff]
  · refine iSup_le fun x => ?_
    by_cases hx : x ∈ J
    · rw [dite_eq_left hx, rank_ereal_exp_eq_payoff]
      exact le_iSup (fun j : J => rankPayoff lam nu (g j) j B) ⟨x, hx⟩
    · rw [dite_eq_right hx, EReal.bot_sub, EReal.coe_mul_bot_of_pos (add_pos lam.property nu.property),
        EReal.exp_bot]
      exact zero_le

/-- The double payoff supremum represents the forward action even at infinite heights. -/
theorem rank_stepTest_eq_singleTest_forwardAction (lam nu : PositiveParameter) (h : C(ℝ, ℝ)) (t : ℝ)
    (ht : 0 < t) (K : Field) :
    rankStepTest lam nu h t ht K = Single.singleTest (Brownian.brownianLaw 2 0) lam nu
      (Single.forwardAction K 0 t ht (fun x => (h x : EReal))) := by
  rw [rankStepTest, rank_singleTest_eq_lintegral_exp]
  congr 1
  apply lintegral_congr
  intro B
  congr 1
  funext y
  rw [Single.forwardAction, rank_iSup_sub_coe, rank_exp_mul_iSup _ (add_pos lam.property nu.property)]
  simp only [← EReal.coe_add, rank_ereal_exp_eq_payoff]

end FPPFluctuations.Landscape.Rank
