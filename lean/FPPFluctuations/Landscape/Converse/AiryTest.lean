module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
import FPPFluctuations.Landscape.Converse.TestBridge
import FPPFluctuations.Landscape.Main.Single.OneFinite.Finish
import FPPFluctuations.Landscape.Main.Single.Wedge.Singleton
import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Semicontinuity.Basic

/-! The identity `eq:airytest` for every law satisfying the continuum criterion: one test, time
one, and a wedge of height zero at zero (landscape.tex lines 750–754 and 766). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Converse

open KPZDirectedLandscape

private def converseOriginWedge : FiniteWedge := ⟨{0}, Finset.singleton_nonempty 0, fun _ => 0⟩

private theorem converse_evolve_origin (K : Field) (t : ℝ) (ht : 0 < t) (y : ℝ) :
    evolveWedge K converseOriginWedge 0 t ht y = fieldAt K 0 t ht 0 y := by
  have hterm (x : converseOriginWedge.sites) :
      converseOriginWedge.height x + fieldAt K 0 t ht x y = fieldAt K 0 t ht 0 y := by
    have hx : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
    rw [hx]
    exact zero_add _
  unfold evolveWedge
  simp only [hterm, Finset.sup'_const]

private theorem converse_origin_test (ν : ProbabilityMeasure C(ℝ, ℝ))
    (hν : isTwoSidedWienerVar2 ν) (lam mu : Ioi (0 : ℝ)) :
    Single.singleTest ν lam mu (Single.wedgeBarrier converseOriginWedge) =
      ENNReal.ofReal (1 / ((lam : ℝ) + mu)) := by
  have hbarrier : Single.wedgeBarrier converseOriginWedge =
      Single.restrictBarrier {0} (fun _ => ((0 : ℝ) : EReal)) := by
    funext x
    by_cases hx : x = 0 <;>
      simp [Single.wedgeBarrier, Single.restrictBarrier, converseOriginWedge, hx]
  rw [hbarrier, Single.singleTest_singleton_height ν hν]
  simp

private theorem converse_measurable_airy_integrand (lam mu : ℝ) :
    Measurable (fun q : Field × C(ℝ, ℝ) => ⨆ y : ℝ, ENNReal.ofReal (Real.exp ((lam + mu) *
      (fieldAt q.1 0 1 zero_lt_one 0 y -
        (q.2 y + 2 * lam * max (-y) 0 + 2 * mu * max y 0))))) := by
  refine (lowerSemicontinuous_iSup fun y => Continuous.lowerSemicontinuous ?_).measurable
  have hfield : Continuous (fun q : Field × C(ℝ, ℝ) => fieldAt q.1 0 1 zero_lt_one 0 y) :=
    (continuous_eval_const (⟨(0, 0, y, 1), zero_lt_one⟩ : R4up)).comp continuous_fst
  have hpath : Continuous (fun q : Field × C(ℝ, ℝ) => q.2 y) :=
    (continuous_eval_const y).comp continuous_snd
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (hfield.sub ((hpath.add_const _).add_const _))))

/-- **The Airy identity** `eq:airytest` for any law satisfying the continuum criterion, with the
Airy process minus the parabola read as the field from the origin over unit time. -/
theorem lintegral_airytest_of_continuum_criterion (μ : FieldLaw) (hμ : continuum_criterion μ)
    (ν : ProbabilityMeasure C(ℝ, ℝ)) (hν : isTwoSidedWienerVar2 ν)
    (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) :
    ∫⁻ q, ⨆ y : ℝ, ENNReal.ofReal (Real.exp ((lam + mu) *
        (fieldAt q.1 0 1 zero_lt_one 0 y -
          (q.2 y + 2 * lam * max (-y) 0 + 2 * mu * max y 0))))
      ∂((μ : Measure Field).prod (ν : Measure C(ℝ, ℝ))) =
      ENNReal.ofReal (Real.exp ((lam ^ 3 + mu ^ 3) / 3)) := by
  let l : Ioi (0 : ℝ) := ⟨lam, hlam⟩
  let m : Ioi (0 : ℝ) := ⟨mu, hmu⟩
  have ha : 0 < lam + mu := add_pos hlam hmu
  have hcancel : ENNReal.ofReal (lam + mu) * ENNReal.ofReal (1 / (lam + mu)) = 1 := by
    rw [← ENNReal.ofReal_mul ha.le, mul_one_div_cancel ha.ne', ENNReal.ofReal_one]
  have hinner (K : Field) :
      (∫⁻ B, ⨆ y : ℝ, ENNReal.ofReal (Real.exp ((lam + mu) *
        (fieldAt K 0 1 zero_lt_one 0 y -
          (B y + 2 * lam * max (-y) 0 + 2 * mu * max y 0)))) ∂(ν : Measure C(ℝ, ℝ))) =
        ENNReal.ofReal (lam + mu) * Single.singleTest ν l m
          (fun y => (evolveWedge K converseOriginWedge 0 1 zero_lt_one y : EReal)) := by
    rw [← brownianTest_eq_singleTest, brownianTest, ← mul_assoc, hcancel, one_mul]
    simp only [converse_evolve_origin, id_eq, l, m]
  rw [lintegral_prod _ (converse_measurable_airy_integrand lam mu).aemeasurable]
  simp only [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (Single.lintegral_singleTest_evolveWedge μ hμ ν hν 1 zero_lt_one converseOriginWedge l m).2,
    converse_origin_test ν hν, mul_left_comm, hcancel, mul_one, one_mul]

end FPPFluctuations.Landscape.Converse

end
