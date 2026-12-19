module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Frozen.Landscape.Defs.WedgeTest
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
public import KPZDirectedLandscape.Frozen.Defs.RestrictSlab
import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
import FPPFluctuations.Landscape.Main.Single.Markov.Adapted
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge

/-! The Brownian tests of Corollary 6.3 are the tests of the rank argument, and at time `t` they
are measurable functions of the field in the slab `[0, t]` (landscape.tex lines 252–258). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Converse

open KPZDirectedLandscape

theorem converse_wiener_eq_brownianLaw {ν : ProbabilityMeasure C(ℝ, ℝ)}
    (hν : isTwoSidedWienerVar2 ν) : ν = Brownian.brownianLaw 2 0 :=
  Brownian.eq_brownianLaw_of_is_two_sided_brownian ((Single.isTwoSidedWienerVar2_iff_kp2 ν).mp hν)

private theorem converse_payoff_eq (lam mu : Ioi (0 : ℝ)) (v x : ℝ) (B : C(ℝ, ℝ)) :
    ENNReal.ofReal (Real.exp (((lam : ℝ) + mu) *
      (v - (B x + 2 * lam * max (-x) 0 + 2 * mu * max x 0)))) = Rank.rankPayoff lam mu v x B := by
  rw [Rank.rankPayoff]
  congr 3
  ring

/-- On a real profile the test is the extended-real test of the single-entry argument. -/
theorem brownianTest_eq_singleTest (ν : ProbabilityMeasure C(ℝ, ℝ)) (lam mu : Ioi (0 : ℝ))
    (h : ℝ → ℝ) :
    brownianTest ν lam mu id h = Single.singleTest ν lam mu (fun x => (h x : EReal)) := by
  simp only [brownianTest, Rank.rank_singleTest_eq_lintegral_exp, Rank.rank_ereal_exp_eq_payoff,
    id_eq, converse_payoff_eq]

/-- The test of the evolved wedge, in terms of the profile and grid tests. -/
theorem wedgeTest_eq_rankTest (lam mu : Ioi (0 : ℝ)) (f : FiniteWedge) (t : ℝ) (K : Field) :
    wedgeTest (Brownian.brownianLaw 2 0) lam mu f t K =
      if ht : 0 < t then Rank.rankProfileTest lam mu (evolveWedgeProfile f 0 t ht K)
      else Rank.rankGridTest lam mu f.sites f.height := by
  unfold wedgeTest
  split_ifs with ht
  · rw [brownianTest_eq_singleTest, Rank.rank_profileTest_eq_singleTest]
    rfl
  · simp only [brownianTest, Rank.rankGridTest, converse_payoff_eq]

/-- The wedge test at time `t` factors measurably through the restriction to the slab `[0, t]`. -/
theorem exists_measurable_wedgeTest_slab (lam mu : Ioi (0 : ℝ)) (f : FiniteWedge) (t : ℝ) :
    ∃ G : C(SlabPoints 0 t, ℝ) → ℝ≥0∞, Measurable G ∧
      wedgeTest (Brownian.brownianLaw 2 0) lam mu f t = G ∘ restrictSlab 0 t := by
  by_cases ht : 0 < t
  · refine ⟨fun k => Single.singleTest (Brownian.brownianLaw 2 0) lam mu fun y =>
      (evolveWedgeProfile f 0 t ht (Single.singleSlabEndpointField ht k) y : EReal), ?_, ?_⟩
    · exact (Single.borelMeasurable_singleTest_continuousBarrier _ lam mu).comp
        ((Single.measurable_single_markovProfile f ht).comp
          (Single.continuous_singleSlabEndpointField ht).measurable)
    · funext K
      rw [wedgeTest, dite_eq_left ht, brownianTest_eq_singleTest]
      rfl
  · refine ⟨fun _ => Rank.rankGridTest lam mu f.sites f.height, measurable_const, ?_⟩
    funext K
    rw [wedgeTest_eq_rankTest, dite_eq_right ht]
    rfl

end FPPFluctuations.Landscape.Converse

end
