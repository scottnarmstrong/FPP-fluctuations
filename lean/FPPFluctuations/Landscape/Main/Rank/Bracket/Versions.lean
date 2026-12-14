module

public import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
public import FPPFluctuations.Landscape.Main.Rank.Step.Filtration
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge

/-! Simultaneous martingale versions of the wedge tests, including their compact-time maximum
moments (ls:387–391). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

/-- Assemble the scalar versions on one event for all times and all entries. -/
theorem rank_exists_wedgeTest_versions_of_inputs
    (h_exists_continuous_singleTest_martingale :
      ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
        (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)),
        ∃ M : ℝ≥0 → Field → ℝ,
          Martingale M (Single.singleUsualFiltration μ) (μ : Measure Field).completion ∧
          (∀ K, Continuous (fun t => M t K)) ∧ (∀ t K, 0 ≤ M t K) ∧
          (∀ᵐ K ∂(μ : Measure Field).completion, ∀ t,
            ENNReal.ofReal (M t K) = Single.singleTestProcess W f lam mu t K) ∧
          ∀ (T : ℝ≥0) (p : ℝ), 0 < p →
            Integrable (fun K => (⨆ t : Icc (0 : ℝ≥0) T, M t K) ^ p)
              (μ : Measure Field).completion)
    {p q : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter) :
    ∃ M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ,
      IsRankWedgeTestVersion μ f lam nu M ∧
      ∀ (i : Fin p) (j : Fin q),
        Martingale (fun t K => M t K i j) (rankFieldFiltration μ) (μ : Measure Field).completion ∧
        (∀ K, Continuous (fun t => M t K i j)) ∧
        ∀ (T : ℝ≥0) (r : ℝ≥0∞), r < ∞ →
          MemLp (fun K => ⨆ t : Icc (0 : ℝ≥0) T, |M t K i j|) r
            (μ : Measure Field).completion := by
  have hW := (Single.isTwoSidedWienerVar2_iff_kp2 _).mpr
    (Brownian.is_two_sided_brownian_brownianLaw 2 0)
  choose X hmart hcont hnonneg hagree hmom using fun (i : Fin p) (j : Fin q) =>
    h_exists_continuous_singleTest_martingale μ hμ _ hW f (lam i) (nu j)
  refine ⟨fun t K i j => X i j t K, ?_, ?_⟩
  · have h : ∀ᵐ K ∂(μ : Measure Field).completion, ∀ i j t,
        ENNReal.ofReal (X i j t K) =
          Single.singleTestProcess (Brownian.brownianLaw 2 0) f (lam i) (nu j) t K :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hagree i j
    filter_upwards [h] with K hK
    intro t i j
    exact ⟨hnonneg i j t K, (hK i j t).trans
      (rank_wedgeTest_eq_singleTestProcess (lam i) (nu j) f t K).symm⟩
  · intro i j
    refine ⟨?_, hcont i j, ?_⟩
    · rw [rank_fieldFiltration_eq_singleUsualFiltration]
      exact hmart i j
    · intro T r hr
      let P := (μ : Measure Field).completion
      let : MeasurableSpace Field := inferInstanceAs
        (MeasurableSpace (NullMeasurableSpace Field (μ : Measure Field)))
      have hmeas : AEStronglyMeasurable
          (fun K : Field => ⨆ t : Icc (0 : ℝ≥0) T, X i j t K) P := by
        have h := (hmom i j T 1 zero_lt_one).aestronglyMeasurable
        simp only [Real.rpow_one] at h
        exact h
      simp only [abs_of_nonneg (hnonneg i j _ _)]
      by_cases hr0 : r = 0
      · exact hr0 ▸ memLp_zero_iff_aestronglyMeasurable.mpr hmeas
      · apply (integrable_norm_rpow_iff hmeas hr0 hr.ne).mp
        have hnorm (K : Field) : ‖⨆ t : Icc (0 : ℝ≥0) T, X i j t K‖ =
            ⨆ t : Icc (0 : ℝ≥0) T, X i j t K := by
          apply Real.norm_of_nonneg
          exact Real.iSup_nonneg fun t => hnonneg i j t K
        simp_rw [hnorm]
        exact hmom i j T r.toReal (ENNReal.toReal_pos hr0 hr.ne)

end FPPFluctuations.Landscape.Rank
