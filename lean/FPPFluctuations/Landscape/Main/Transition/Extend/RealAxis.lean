module

public import FPPFluctuations.Landscape.Main.Transition.Extend.ProfileSeries
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import FPPFluctuations.Landscape.Main.Transition.Extend.GraphLimit
import FPPFluctuations.Landscape.Main.Rank.Bridge.Exhaustion
import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities

/-! Identification of the analytic extension with the positive real Brownian test
of landscape.tex lines 252–257 and 412–415. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The Brownian transform on either of the profile carriers used in ls:713–729. -/
@[expose] noncomputable def barrierTransform (h : FiniteWedge ⊕ ParabolicBarrier)
    (lam mu : RightHalfPlane) : ℂ :=
  h.elim (fun f => wedgeTransform f lam mu) (fun g => profileTransform g lam mu)

private theorem profile_rank_grids_fill (J : ℕ → Finset ℝ) (hm : Monotone J)
    (hd : Dense (⋃ n, (J n : Set ℝ))) : Rank.rankGridsFill J := by
  classical
  intro R ε hε
  let U (n : ℕ) := ⋃ j : J n, Metric.ball (j : ℝ) ε
  have hU (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hcover : Icc (-R) R ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨j, hj, hjJ⟩ := Metric.dense_iff.mp hd x ε hε
    obtain ⟨n, hn⟩ := mem_iUnion.mp hjJ
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨j, hn⟩, by
      simpa only [Metric.mem_ball, dist_comm] using (Metric.mem_ball.mp hj)⟩⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U hU hcover
  filter_upwards [eventually_ge_atTop (∑ k ∈ s, k)] with n hn
  intro y hy
  obtain ⟨k, hyk⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hk, hyU⟩ := mem_iUnion.mp hyk
  obtain ⟨j, hj⟩ := mem_iUnion.mp hyU
  have hkn := (Finset.single_le_sum (f := id) (fun a _ => Nat.zero_le a) hk).trans hn
  exact ⟨j, hm hkn j.property, by simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hj⟩

theorem profileTransform_eq_rankProfileTest_at_real (h : ParabolicBarrier)
    (lam mu : Ioi (0 : ℝ)) :
    profileTransform h ⟨((lam : ℝ) : ℂ), lam.property⟩ ⟨((mu : ℝ) : ℂ), mu.property⟩ =
      ((Rank.rankProfileTest lam mu h.val).toReal : ℂ) := by
  let l : RightHalfPlane := ⟨((lam : ℝ) : ℂ), lam.property⟩
  let m : RightHalfPlane := ⟨((mu : ℝ) : ℂ), mu.property⟩
  let W n := KPZFixedPoint.graphWedge h.val (profileRationalGrid n) (profileRationalGrid_nonempty n)
  let G n := Rank.rankGridTest lam mu (profileRationalGrid n) (fun j => h.val j)
  have hfill := profile_rank_grids_fill _ profileRationalGrid_monotone profileRationalGrid_dense
  let T := Single.singleTest (Brownian.brownianLaw 2 0) lam mu (fun x => (h.val x : EReal))
  have hT : Rank.rankProfileTest lam mu h.val = T :=
    Rank.rank_profileTest_eq_singleTest lam mu h.val
  have hG : Tendsto G atTop (𝓝 T) :=
    hT ▸ Rank.rank_test_grid_exhaustion lam mu h.val _ profileRationalGrid_monotone hfill
  obtain ⟨M, c, hc, hh⟩ := h.property
  have hfin : T ≠ ⊤ := hT ▸ (Rank.rank_profileTest_lt_top_of_upper_parabola lam mu M c hc h.val hh).ne
  have hgrid (n : ℕ) : G n ≠ ⊤ := (Rank.rank_gridTest_lt_top lam mu _ _).ne
  have hreal := (ENNReal.tendsto_toReal_iff hgrid hfin).mpr hG
  have hcomplex : Tendsto (fun n => (↑(G n).toReal : ℂ)) atTop (𝓝 ((T.toReal : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hw : Tendsto (fun n => wedgeTransform (W n) l m) atTop (𝓝 (profileTransform h l m)) :=
    tendsto_graphWedge_profileTransform h _ profileRationalGrid_nonempty profileRationalGrid_monotone
      profileRationalGrid_dense l m
  rw [hT]
  exact tendsto_nhds_unique hw
    (hcomplex.congr fun n => (Rank.rank_wedgeTransform_eq_gridTest (W n) lam mu).symm)

end FPPFluctuations.Landscape.Transition
