module

public import FPPFluctuations.Landscape.Main.Transition.Cells.CommonGrid
public import FPPFluctuations.Landscape.Main.Transition.Cells.HitWeight
public import KPZDirectedLandscape.Frozen.Defs.WedgeTransform
import KPZDirectedLandscape.KPZFixedPoint.Recenter.AnchorGrid
import Mathlib.MeasureTheory.Integral.Prod

/-! Hit weights on a finite grid and their Lebesgue-height representation.
The normalization on the grid uses absolute terminal coordinates, so it
is preserved when the grid law is reanchored. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

noncomputable def cellGridHit (h : ℝ → ℝ) {S K : Finset ℝ} (hs : S ⊆ K) (l r : K)
    (lam mu : RightHalfPlane) (Y : K → ℝ) : ℂ := by
  classical
  exact if ∃ x : S, Y ⟨x, hs x.property⟩ ≤ h x then
    Complex.exp ((lam : ℂ) * Y l + (mu : ℂ) * Y r +
      ((l : ℝ) * (lam : ℂ) ^ 2 - (r : ℝ) * (mu : ℂ) ^ 2))
  else 0

theorem measurable_cellGridHit (h : ℝ → ℝ) {S K : Finset ℝ} (hs : S ⊆ K) (l r : K)
    (lam mu : RightHalfPlane) : Measurable (cellGridHit h hs l r lam mu) := by
  classical
  apply Measurable.ite
  · rw [← Set.iUnion_ofPred]
    exact MeasurableSet.iUnion fun x : S =>
      measurableSet_le (measurable_pi_apply (⟨x, hs x.property⟩ : K)) measurable_const
  · fun_prop
  · exact measurable_const

private theorem cellGridHit_sample (h : ℝ → ℝ) {S K : Finset ℝ} (hs : S ⊆ K) (l r : K)
    (a : ℝ) (lam mu : RightHalfPlane) (p : ℝ × C(ℝ, ℝ)) :
    cellGridHit h hs l r lam mu (cellSample a K p) =
      cellPathHit h S a l r lam mu ((l : ℝ) * (lam : ℂ) ^ 2 - (r : ℝ) * (mu : ℂ) ^ 2)
        p.1 p.2 := by
  classical
  unfold cellGridHit cellPathHit cellSample
  split_ifs
  · push_cast
    rfl
  · rfl

theorem integrable_cellGridHit (h : ℝ → ℝ) {S K : Finset ℝ} (hs : S ⊆ K) (l r : K)
    (a : ℝ) (lam mu : RightHalfPlane) :
    Integrable (cellGridHit h hs l r lam mu) (Brownian.gridLebesgue a K) := by
  rw [← map_cellSample a K, integrable_map_measure
    (measurable_cellGridHit h hs l r lam mu).aestronglyMeasurable
    (measurable_cellSample a K).aemeasurable]
  exact (integrable_cellPathHit h S a l r lam mu _).2.congr
    (Eventually.of_forall fun p => (cellGridHit_sample h hs l r a lam mu p).symm)

theorem integral_cellGridHit (h : ℝ → ℝ) {S K : Finset ℝ} (hs : S ⊆ K) (l r : K)
    (a : ℝ) (lam mu : RightHalfPlane) :
    (∫ Y, cellGridHit h hs l r lam mu Y ∂Brownian.gridLebesgue a K) =
      ∫ z : ℝ, ∫ B : C(ℝ, ℝ),
        cellPathHit h S a l r lam mu ((l : ℝ) * (lam : ℂ) ^ 2 - (r : ℝ) * (mu : ℂ) ^ 2) z B
        ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  rw [← map_cellSample a K, integral_map (measurable_cellSample a K).aemeasurable
    (measurable_cellGridHit h hs l r lam mu).aestronglyMeasurable]
  simp_rw [cellGridHit_sample]
  exact integral_prod _ (integrable_cellPathHit h S a l r lam mu _).2

theorem integral_cellGridHit_restrict (h : ℝ → ℝ) {S K I : Finset ℝ}
    (hs : S ⊆ I) (hi : I ⊆ K) (l r : I) (a : ℝ) (lam mu : RightHalfPlane) :
    (∫ Y, cellGridHit h (hs.trans hi) ⟨l, hi l.property⟩ ⟨r, hi r.property⟩ lam mu Y
      ∂Brownian.gridLebesgue a K) =
    ∫ Y, cellGridHit h hs l r lam mu Y ∂Brownian.gridLebesgue a I := by
  rw [← KPZFixedPoint.recenter_gridLebesgue_restrict a hi,
    integral_map (Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable
      (measurable_cellGridHit h hs l r lam mu).aestronglyMeasurable]
  rfl

noncomputable def gridBarrierTransform (h : ℝ → ℝ) (S : Finset ℝ)
    (lam mu : RightHalfPlane) : ℂ :=
  if hS : S.Nonempty then wedgeTransform ⟨S, hS, fun x => h x⟩ lam mu else 0

theorem gridBarrierTransform_eq_cellGridHit (h : ℝ → ℝ) {S : Finset ℝ} (hs : S.Nonempty)
    (lam mu : RightHalfPlane) :
    let w : FiniteWedge := ⟨S, hs, fun x => h x⟩
    let K := wedgeGrid w
    let hsK : S ⊆ K := fun _ hx => by simp [K, w, wedgeGrid, hx]
    let l : K := ⟨-wedgeRadius w, by simp [K, wedgeGrid]⟩
    let r : K := ⟨wedgeRadius w, by simp [K, wedgeGrid]⟩
    gridBarrierTransform h S lam mu =
      ∫ Y, cellGridHit h hsK l r lam mu Y ∂Brownian.gridLebesgue 0 K := by
  classical
  dsimp only
  rw [gridBarrierTransform, dite_eq_left hs]
  let w : FiniteWedge := ⟨S, hs, fun x => h x⟩
  let K := wedgeGrid w
  let hsK : S ⊆ K := fun _ hx => by simp [K, w, wedgeGrid, hx]
  let l : K := ⟨-wedgeRadius w, by simp [K, wedgeGrid]⟩
  let r : K := ⟨wedgeRadius w, by simp [K, wedgeGrid]⟩
  let F := cellGridHit h hsK l r lam mu
  have he (z : ℝ) (b : K → ℝ) :
      F (Brownian.gridHeights 0 0 z K b) = wedgeTransformIntegrand w lam mu z b := by
    unfold F cellGridHit wedgeTransformIntegrand
    simp only [Brownian.gridHeights, zero_mul, add_zero, ← KPZFixedPoint.recenter_rootGridBrownian_eq]
    split_ifs
    · congr 1
      dsimp only [l, r]
      push_cast
      ring
    · rfl
  change wedgeTransform w lam mu = ∫ Y, F Y ∂Brownian.gridLebesgue 0 K
  have hF := integrable_cellGridHit h hsK l r 0 lam mu
  unfold Brownian.gridLebesgue at hF ⊢
  have hmeas := measurable_cellGridHit h hsK l r lam mu
  rw [integrable_map_measure hmeas.aestronglyMeasurable (Brownian.measurable_gridHeights_joint 0 K).aemeasurable,
    ← KPZFixedPoint.recenter_rootGridGaussian_eq] at hF
  let : IsProbabilityMeasure (gridGaussian K) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  rw [integral_map (Brownian.measurable_gridHeights_joint 0 K).aemeasurable hmeas.aestronglyMeasurable,
    ← KPZFixedPoint.recenter_rootGridGaussian_eq]
  have hprod := integral_prod _ hF
  simp only [Function.comp_apply] at hprod
  rw [hprod]
  unfold F at he
  simp_rw [he]
  rfl

end FPPFluctuations.Landscape.Transition
