module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import KPZDirectedLandscape.Brownian.Anchor.HeightLaw
import KPZDirectedLandscape.Brownian.Fdd.GridLaw
import KPZDirectedLandscape.KPZFixedPoint.Recenter.AnchorGrid
import Mathlib.MeasureTheory.Integral.Prod

/-! Sampling the variance-two Brownian path and adding an independent Lebesgue
height gives the finite grid law at the chosen anchor. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The Brownian height at a site with a prescribed height at the anchor. -/
noncomputable def cellSample (a : ℝ) (K : Finset ℝ) (p : ℝ × C(ℝ, ℝ)) (x : K) : ℝ :=
  p.1 + p.2 ((x : ℝ) - a)

theorem measurable_cellSample (a : ℝ) (K : Finset ℝ) : Measurable (cellSample a K) :=
  .of_eval fun x => measurable_fst.add ((ContinuousMap.measurable_eval ((x : ℝ) - a)).comp
    measurable_snd)

private theorem map_cellSample_zero (K : Finset ℝ) :
    (volume.prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))).map (cellSample 0 K) =
      Brownian.gridLebesgue 0 K := by
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let E (B : C(ℝ, ℝ)) (x : K) := B x
  let G := Brownian.gridGaussian 2 0 K
  let H := Brownian.gridHeights 0 0 0 K
  let A (p : ℝ × (K → ℝ)) (x : K) := p.1 + p.2 x
  have hmE : Measurable E := .of_eval fun x => ContinuousMap.measurable_eval (x : ℝ)
  have hmH : Measurable H := Brownian.measurable_gridHeights 0 0 0 K
  have hmA : Measurable A :=
    .of_eval fun x => measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  let : IsProbabilityMeasure G := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have he : W.map E = G.map H :=
    (Brownian.is_two_sided_brownian_iff_gridLaw 2 0 _).mp
      (Brownian.is_two_sided_brownian_brownianLaw 2 0) K
  have hp := Measure.map_prod_map (volume : Measure ℝ) W measurable_id hmE
  have hg := Measure.map_prod_map (volume : Measure ℝ) G measurable_id hmH
  rw [Measure.map_id, he] at hp
  rw [Measure.map_id] at hg
  rw [hg] at hp
  change (volume.prod W).map (cellSample 0 K) =
    (volume.prod G).map (fun p => Brownian.gridHeights 0 0 p.1 K p.2)
  have hs : cellSample 0 K = A ∘ Prod.map id E := by
    funext p x
    simp only [cellSample, sub_zero, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, A, E]
  have ht : (fun p : ℝ × (K → ℝ) => Brownian.gridHeights 0 0 p.1 K p.2) =
      A ∘ Prod.map id H := by
    funext p x
    simp only [Function.comp_apply, Prod.map_fst, id_eq, Prod.map_snd, A, H,
      Brownian.gridHeights, zero_mul, add_zero, zero_add]
  rw [hs, ht, ← Measure.map_map hmA (measurable_id.prodMap hmE),
    ← Measure.map_map hmA (measurable_id.prodMap hmH), hp]

theorem map_cellSample (a : ℝ) (K : Finset ℝ) :
    (volume.prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))).map (cellSample a K) =
      Brownian.gridLebesgue a K := by
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let e := KPZFixedPoint.recenterGridEquiv a K
  let P := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hP (w : K → ℝ) (x : K) : P w (e x) = w x :=
    MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  have hs : P ∘ cellSample a K = cellSample 0 (K.image fun y => y - a) := by
    funext p y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Function.comp_apply, hP]
    change p.1 + p.2 ((x : ℝ) - a) = p.1 + p.2 ((x : ℝ) - a - 0)
    rw [sub_zero]
  have hh : ((volume.prod W).map (cellSample a K)).map P =
      (Brownian.gridLebesgue a K).map P := by
    rw [Measure.map_map P.measurable (measurable_cellSample _ _), hs, map_cellSample_zero]
    exact (KPZFixedPoint.recenter_gridLebesgue_translate a K).symm
  have he := congrArg (Measure.map P.symm) hh
  rw [Measure.map_map P.symm.measurable P.measurable,
    Measure.map_map P.symm.measurable P.measurable] at he
  simpa only [MeasurableEquiv.symm_comp_self, Measure.map_id] using he

end FPPFluctuations.Landscape.Transition
