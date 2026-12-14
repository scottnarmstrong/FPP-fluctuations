module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import FPPFluctuations.Landscape.Main.Single.Markov.Defs
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import Mathlib.Data.Matrix.Basic
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransform
import FPPFluctuations.Landscape.Main.Single.Wedge.Transform
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge

/-! Pointwise compatibility between rank tests and the single-entry process (ls:252–264, 387–390). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

noncomputable def rankWedgeTest (lam nu : PositiveParameter) (f : FiniteWedge)
    (t : ℝ≥0) (K : Field) : ℝ≥0∞ :=
  if ht : 0 < (t : ℝ) then
    ENNReal.ofReal (Real.exp (-(t : ℝ) * (lam.1 ^ 3 + nu.1 ^ 3) / 3)) *
      rankProfileTest lam nu (evolveWedgeProfile f 0 t ht K)
  else rankGridTest lam nu f.sites f.height

def IsRankWedgeTestVersion {p q : ℕ} (μ : FieldLaw) (f : FiniteWedge)
    (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
    (M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ᵐ K ∂(μ : Measure Field), ∀ t i j,
    0 ≤ M t K i j ∧ ENNReal.ofReal (M t K i j) = rankWedgeTest (lam i) (nu j) f t K

theorem rank_gridTest_eq_singleTest (lam nu : PositiveParameter) (J : Finset ℝ) (g : J → ℝ)
    [DecidablePred (fun x : ℝ => x ∈ J)] :
    rankGridTest lam nu J g = Single.singleTest (Brownian.brownianLaw 2 0) lam nu
      (fun x => if hx : x ∈ J then (g ⟨x, hx⟩ : EReal) else ⊥) :=
  rank_gridTest_eq_singleTest_on_sites lam nu J g

theorem rank_profileTest_eq_singleTest (lam nu : PositiveParameter) (h : C(ℝ, ℝ)) :
    rankProfileTest lam nu h =
      Single.singleTest (Brownian.brownianLaw 2 0) lam nu (fun x => (h x : EReal)) := by
  simp only [rankProfileTest, rank_singleTest_eq_lintegral_exp, rank_ereal_exp_eq_payoff]

theorem rank_stepTest_eq_singleTest (lam nu : PositiveParameter) (h : C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (K : Field) :
    rankStepTest lam nu h t ht K =
      Single.singleTest (Brownian.brownianLaw 2 0) lam nu
        (Single.forwardAction K 0 t ht (fun x => (h x : EReal))) :=
  rank_stepTest_eq_singleTest_forwardAction lam nu h t ht K

private theorem rank_gridTest_eq_wedgeBarrier (f : FiniteWedge) (lam nu : PositiveParameter) :
    rankGridTest lam nu f.sites f.height =
      Single.singleTest (Brownian.brownianLaw 2 0) lam nu (Single.wedgeBarrier f) := by
  classical
  exact rank_gridTest_eq_singleTest lam nu f.sites f.height

theorem rank_wedgeTest_eq_singleTestProcess (lam nu : PositiveParameter) (f : FiniteWedge)
    (t : ℝ≥0) (K : Field) :
    rankWedgeTest lam nu f t K =
      Single.singleTestProcess (Brownian.brownianLaw 2 0) f lam nu t K := by
  by_cases ht : 0 < (t : ℝ)
  · rw [rankWedgeTest, dite_eq_left ht, Single.singleTestProcess,
      Single.singleWedgeEvolution, dite_eq_left ht, rank_profileTest_eq_singleTest]
    rfl
  · have ht₀ : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (le_of_not_gt ht) t.coe_nonneg)
    subst t
    simpa [rankWedgeTest, Single.singleTestProcess, Single.singleWedgeEvolution] using
      rank_gridTest_eq_wedgeBarrier f lam nu

theorem rank_wedgeTransform_eq_gridTest (f : FiniteWedge) (lam nu : PositiveParameter) :
    wedgeTransform f ⟨((lam : ℝ) : ℂ), lam.property⟩ ⟨((nu : ℝ) : ℂ), nu.property⟩ =
      ((rankGridTest lam nu f.sites f.height).toReal : ℂ) := by
  rw [rank_gridTest_eq_wedgeBarrier]
  exact Single.wedgeTransform_eq_singleTest _ ((Single.isTwoSidedWienerVar2_iff_kp2 _).mpr
    (Brownian.is_two_sided_brownian_brownianLaw 2 0)) f lam nu

end FPPFluctuations.Landscape.Rank
