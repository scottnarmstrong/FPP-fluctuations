module

public import FPPFluctuations.Landscape.Main.Rank.Finite.HeightIntegral
public import FPPFluctuations.Landscape.Prereq.Brownian.Anchor.HeightLaw
import FPPFluctuations.Landscape.Prereq.Brownian.Anchor.Reanchor
import FPPFluctuations.Landscape.Prereq.Brownian.Fdd.GridLaw

/-! Projection of the weighted hit test onto absolute heights on a finite grid.
The projection retains both tilt endpoints and permits any Lebesgue anchor. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Adding an independent Lebesgue height to Brownian motion gives the anchored height law
on every finite projection. -/
theorem rank_map_absolute_heights (K : Finset ℝ) (a : ℝ) :
    (volume.prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))).map
      (fun p : ℝ × C(ℝ, ℝ) => fun x : K => p.1 + p.2 x) = Brownian.gridLebesgue a K := by
  let W : Measure C(ℝ, ℝ) := Brownian.brownianLaw 2 0
  let μ := Brownian.gridGaussian 2 0 K
  let E (B : C(ℝ, ℝ)) (x : K) := B x
  let G := Brownian.gridHeights 0 0 0 K
  let A (p : ℝ × (K → ℝ)) (x : K) := p.1 + p.2 x
  have hE : Measurable E := .of_eval fun x => ContinuousMap.measurable_eval (x : ℝ)
  have hG : Measurable G := Brownian.measurable_gridHeights 0 0 0 K
  have hA : Measurable A :=
    .of_eval fun x => measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : K =>
      gaussianReal 0 (Brownian.gridIncrementVariance 2 0 K j)))
  have hW : W.map E = μ.map G :=
    (Brownian.is_two_sided_brownian_iff_gridLaw 2 0 (Brownian.brownianLaw 2 0)).mp
      (Brownian.is_two_sided_brownian_brownianLaw 2 0) K
  have hEprod := Measure.map_prod_map (volume : Measure ℝ) W measurable_id hE
  have hGprod := Measure.map_prod_map (volume : Measure ℝ) μ measurable_id hG
  rw [Measure.map_id, hW] at hEprod
  rw [Measure.map_id] at hGprod
  rw [← Brownian.gridLebesgue_reanchor K 0 a]
  change ((volume : Measure ℝ).prod W).map (A ∘ Prod.map id E) =
    ((volume : Measure ℝ).prod μ).map (fun p => Brownian.gridHeights 0 0 p.1 K p.2)
  rw [← Measure.map_map hA (measurable_id.prodMap hE), ← hEprod, hGprod,
    Measure.map_map hA (measurable_id.prodMap hG)]
  congr 1
  funext p x
  change p.1 + Brownian.gridHeights 0 0 0 K p.2 x =
    Brownian.gridHeights 0 0 p.1 K p.2 x
  simp only [Brownian.gridHeights, zero_mul, add_zero, zero_add]

/-- The weighted hit test on any grid containing the barrier sites and both endpoints.
Taking a supergrid that also contains the anchor retains its absolute height. -/
theorem rank_gridTest_eq_lintegral_gridLebesgue (lam nu : PositiveParameter)
    {J K : Finset ℝ} (g : J → ℝ) (R : ℝ≥0) (hJ : ∀ j : J, |(j : ℝ)| ≤ R)
    (hJK : J ⊆ K) (hleft : -(R : ℝ) ∈ K) (hright : (R : ℝ) ∈ K) (a : ℝ) :
    rankGridTest lam nu J g =
      ∫⁻ y : K → ℝ,
        {y : K → ℝ | ∃ j : J, y ⟨j, hJK j.property⟩ ≤ g j}.indicator
          (fun y => ENNReal.ofReal (Real.exp (lam.1 * y ⟨-(R : ℝ), hleft⟩ +
            nu.1 * y ⟨(R : ℝ), hright⟩ - R * (lam.1 ^ 2 + nu.1 ^ 2)))) y
        ∂(Brownian.gridLebesgue a K) := by
  let S : Set (K → ℝ) := {y | ∃ j : J, y ⟨j, hJK j.property⟩ ≤ g j}
  let D (y : K → ℝ) := ENNReal.ofReal (Real.exp (lam.1 * y ⟨-(R : ℝ), hleft⟩ +
    nu.1 * y ⟨(R : ℝ), hright⟩ - R * (lam.1 ^ 2 + nu.1 ^ 2)))
  let E (p : ℝ × C(ℝ, ℝ)) (x : K) := p.1 + p.2 x
  have hE : Measurable E :=
    .of_eval fun x => measurable_fst.add ((ContinuousMap.measurable_eval (x : ℝ)).comp measurable_snd)
  have hS : MeasurableSet S := by
    rw [show S = ⋃ j : J, {y : K → ℝ | y ⟨j, hJK j.property⟩ ≤ g j} by
      ext y
      simp [S]]
    exact MeasurableSet.iUnion fun _ => measurableSet_le (measurable_pi_apply _) measurable_const
  have hD : Measurable D :=
    (((measurable_const.mul (measurable_pi_apply (⟨-(R : ℝ), hleft⟩ : K))).add
      (measurable_const.mul (measurable_pi_apply (⟨(R : ℝ), hright⟩ : K)))).sub
      measurable_const).exp.ennreal_ofReal
  change _ = ∫⁻ y, S.indicator D y ∂(Brownian.gridLebesgue a K)
  rw [← rank_map_absolute_heights K a, lintegral_map (hD.indicator hS) hE,
    rank_gridTest_eq_lintegral_hit lam nu J g R hJ]
  exact lintegral_congr fun w =>
    indicator_comp_right E (s := S) (g := D) (x := w)

end FPPFluctuations.Landscape.Rank
