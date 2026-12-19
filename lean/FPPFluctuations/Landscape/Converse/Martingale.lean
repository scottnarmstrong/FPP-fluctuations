module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Frozen.Landscape.Defs.WedgeTest
public import KPZDirectedLandscape.Frozen.Defs.RestrictSlab
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import FPPFluctuations.Landscape.Converse.TestBridge
import FPPFluctuations.Landscape.Main.Rank.Determinant.Finish
import FPPFluctuations.Landscape.Main.Rank.Step.StepKernel
import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities

/-! The discounted determinants of wedge tests are martingales in the natural slab filtration,
for every law satisfying the continuum criterion (landscape.tex lines 600–619 and 748–749). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Converse

open KPZDirectedLandscape

/-- Integrability and set integrals of Borel functions agree on the completed field space. -/
private theorem converse_completion_transfer (μ : FieldLaw) {g : Field → ℝ}
    (hg : Measurable g) {A : Set Field} (hA : MeasurableSet A) :
    (Integrable (fun K : NullMeasurableSpace Field (μ : Measure Field) => g K)
        (μ : Measure Field).completion → Integrable g (μ : Measure Field)) ∧
      ∫ K : NullMeasurableSpace Field (μ : Measure Field) in A, g K
          ∂(μ : Measure Field).completion = ∫ K in A, g K ∂(μ : Measure Field) := by
  let forget : NullMeasurableSpace Field (μ : Measure Field) → Field := fun K => K
  have hm : Measurable forget := fun B hB => hB.nullMeasurableSet
  have hmap : (μ : Measure Field).completion.map forget = (μ : Measure Field) :=
    (Rank.rank_step_map_completion μ measurable_id).trans Measure.map_id
  refine ⟨fun hi => ?_, ?_⟩
  · rw [← hmap]
    exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mpr hi
  · conv_rhs => rw [← hmap]
    exact (setIntegral_map hA hg.aestronglyMeasurable hm.aemeasurable).symm

private theorem converse_slabPast_le_filtration (μ : FieldLaw) (s : ℝ≥0) :
    MeasurableSpace.comap (restrictSlab 0 s) inferInstance ≤ Rank.rankFieldFiltration μ s := by
  rw [Rank.rank_fieldFiltration_eq_singleUsualFiltration]
  unfold Single.singleUsualFiltration
  rw [Filtration.rightCont_eq]
  exact le_iInf₂ fun u hsu => (Single.single_slab_comap_le le_rfl hsu.le).trans le_sup_left

private theorem converse_measurable_det {X : Type*} [MeasurableSpace X] {k : ℕ}
    {F : X → Fin k → Fin k → ℝ} (hF : ∀ i j, Measurable fun x => F x i j) :
    Measurable fun x => (Matrix.of fun i j => F x i j).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun s _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hF (s i) i)

/-- **The determinant martingales** for any law satisfying the continuum criterion. At each time
the tests are almost surely finite, the discounted determinant is a Borel function of the field
in the slab `[0, t]`, it is integrable, and its integrals over past events do not change. -/
theorem wedgeTest_det_martingale_of_continuum_criterion (μ : FieldLaw)
    (hμ : continuum_criterion μ) (ν : ProbabilityMeasure C(ℝ, ℝ)) (hν : isTwoSidedWienerVar2 ν)
    (f : FiniteWedge) (k : ℕ) (lam mu : Fin k → Ioi (0 : ℝ)) :
    let M := fun (t : ℝ) (K : Field) =>
      Real.exp (-(t / 3) * ∑ i, (((lam i : ℝ)) ^ 3 + ((mu i : ℝ)) ^ 3)) *
        (Matrix.of fun i j => (wedgeTest ν (lam i) (mu j) f t K).toReal).det
    (∀ t : ℝ, 0 ≤ t → ∀ᵐ K ∂(μ : Measure Field),
      ∀ i j, wedgeTest ν (lam i) (mu j) f t K ≠ ∞) ∧
    (∀ t : ℝ, 0 ≤ t →
      Measurable[MeasurableSpace.comap (restrictSlab 0 t) inferInstance] (M t)) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Integrable (M t) (μ : Measure Field) ∧
      ∀ A : Set Field,
        MeasurableSet[MeasurableSpace.comap (restrictSlab 0 s) inferInstance] A →
        ∫ K in A, M t K ∂(μ : Measure Field) = ∫ K in A, M s K ∂(μ : Measure Field) := by
  intro M
  obtain rfl := converse_wiener_eq_brownianLaw hν
  obtain ⟨N, hN, hmart, -, -, hident⟩ := Rank.rank_wedgeTest_det_martingale μ hμ f lam mu
  have hprob : IsProbabilityMeasure (μ : Measure Field).completion :=
    ⟨(Measure.completion_apply _ _).trans measure_univ⟩
  have hfin : SigmaFiniteFiltration (μ : Measure Field).completion (Rank.rankFieldFiltration μ) :=
    IsFiniteMeasure.sigmaFiniteFiltration _ _
  have hslab (t : ℝ) :
      Measurable[MeasurableSpace.comap (restrictSlab 0 t) inferInstance] (M t) := by
    choose G hG hfactor using fun i j => exists_measurable_wedgeTest_slab (lam i) (mu j) f t
    have hM : M t = (fun k => Real.exp (-(t / 3) *
        ∑ i, (((lam i : ℝ)) ^ 3 + ((mu i : ℝ)) ^ 3)) *
          (Matrix.of fun i j => (G i j k).toReal).det) ∘ restrictSlab 0 t := by
      funext K
      simp only [M, hfactor, Function.comp_apply]
    rw [hM]
    exact (measurable_const.mul (converse_measurable_det fun i j =>
      (hG i j).ennreal_toReal)).comp (comap_measurable _)
  have hborel (t : ℝ) : Measurable (M t) :=
    (hslab t).mono (Single.single_measurable_restrictSlab 0 t).comap_le le_rfl
  have hversion (t : ℝ≥0) : ∀ᵐ K ∂(μ : Measure Field), (N t K).det = M t K := by
    filter_upwards [hident] with K hK
    rw [hK t]
    simp only [M, wedgeTest_eq_rankTest]
    congr 2
    · ring
    · ext i j
      simp only [Matrix.of_apply]
      split_ifs <;> rfl
  have hint (t : ℝ≥0) : Integrable (M t) (μ : Measure Field) :=
    (converse_completion_transfer μ (hborel t) MeasurableSet.univ).1
      ((hmart.integrable t).congr (hversion t))
  refine ⟨fun t ht => ?_, fun t _ => hslab t, fun s t hs hst => ?_⟩
  · lift t to ℝ≥0 using ht
    filter_upwards [hN] with K hK i j
    have htest : ENNReal.ofReal (N t K i j) = Rank.rankWedgeTest (lam i) (mu j) f t K :=
      (hK t i j).2
    unfold Rank.rankWedgeTest at htest
    rw [wedgeTest_eq_rankTest]
    split_ifs at htest ⊢ with hpos
    · intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at htest
      exact ENNReal.ofReal_ne_top htest
    · exact (Rank.rank_gridTest_lt_top _ _ _ _).ne
  · lift s to ℝ≥0 using hs
    lift t to ℝ≥0 using s.coe_nonneg.trans hst
    refine ⟨hint t, fun A hA => ?_⟩
    have hAB : MeasurableSet A := (Single.single_measurable_restrictSlab 0 s).comap_le A hA
    have hstep := Martingale.setIntegral_eq
      (Ω := NullMeasurableSpace Field (μ : Measure Field)) (μ := (μ : Measure Field).completion)
      hmart (NNReal.coe_le_coe.mp hst) (converse_slabPast_le_filtration μ s A hA)
    rw [← (converse_completion_transfer μ (hborel t) hAB).2,
      ← (converse_completion_transfer μ (hborel s) hAB).2]
    have hcongr (r : ℝ≥0) :
        ∫ K : NullMeasurableSpace Field (μ : Measure Field) in A, M r K
            ∂(μ : Measure Field).completion =
          ∫ K : NullMeasurableSpace Field (μ : Measure Field) in A, (N r K).det
            ∂(μ : Measure Field).completion :=
      integral_congr_ae (ae_restrict_of_ae
        (show ∀ᵐ K ∂(μ : Measure Field), M r K = (N r K).det from
          (hversion r).mono fun _ h => h.symm))
    rw [hcongr t, hcongr s]
    exact hstep.symm

end FPPFluctuations.Landscape.Converse

end
