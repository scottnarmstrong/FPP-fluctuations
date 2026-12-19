module

public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZDirectedLandscape.Frozen.Defs.ShiftField
import FPPFluctuations.Landscape.Main.Transition.Stop.StopTime

/-!
# Time stationarity of finite-wedge evolution events

Under a shift-invariant field law, the joint law of a finite-wedge evolution over `[s, t]`
sampled at finitely many sites equals that over `[0, t - s]` (ls:735–742).
-/

public section

open MeasureTheory Set

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Shifting a field by time `s` turns evolution over `[0, t - s]` into evolution over `[s, t]`. -/
theorem evolveWedge_shiftField_time (K : Field) (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (y : ℝ) :
    evolveWedge (shiftField 0 s K) h 0 (t - s) (sub_pos.mpr hst) y =
      evolveWedge K h s t hst y := by
  unfold evolveWedge
  congr 1
  funext x
  congr 1
  unfold fieldAt shiftField
  rw [ContinuousMap.comp_apply]
  congr 1
  apply Subtype.ext
  change ((x : ℝ) + 0, 0 + s, y + 0, t - s + s) = ((x : ℝ), s, y, t)
  simp only [add_zero, zero_add, sub_add_cancel]

/-- Finite-dimensional finite-wedge evolution events are measurable in the field. -/
theorem measurableSet_evolveWedge_le {m : ℕ} (h : FiniteWedge) (u : ℝ) (hu : 0 < u)
    (ξ b : Fin m → ℝ) :
    MeasurableSet {K : Field | ∀ i, evolveWedge K h 0 u hu (ξ i) ≤ b i} := by
  have hcont (y : ℝ) : Continuous (fun K : Field => evolveWedge K h 0 u hu y) :=
    (continuous_stop_wedge_eval h).comp
      (continuous_id.prodMk (continuous_const (y := ((⟨u, hu⟩ : Ioi (0 : ℝ)), y))))
  rw [ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le (hcont (ξ i)) continuous_const).measurableSet

/-- Under a law invariant under all space-time shifts, the joint distribution function of a
finite-wedge evolution over `[s, t]` equals that over `[0, t - s]`. -/
theorem measureReal_evolveWedge_shift {m : ℕ} (μ : FieldLaw)
    (hstat : ∀ a b : ℝ, (μ : Measure Field).map (shiftField a b) = (μ : Measure Field))
    (h : FiniteWedge) (s t : ℝ) (hst : s < t) (ξ b : Fin m → ℝ) :
    (μ : Measure Field).real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      (μ : Measure Field).real
        {K | ∀ i, evolveWedge K h 0 (t - s) (sub_pos.mpr hst) (ξ i) ≤ b i} := by
  have hshift : Measurable (shiftField 0 s) := (ContinuousMap.continuous_precomp _).measurable
  have hpre : shiftField 0 s ⁻¹'
      {K | ∀ i, evolveWedge K h 0 (t - s) (sub_pos.mpr hst) (ξ i) ≤ b i} =
      {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} := by
    ext K
    simp only [mem_preimage, mem_ofPred_eq]
    exact forall_congr' fun i => by rw [evolveWedge_shiftField_time]
  rw [← hpre, ← map_measureReal_apply hshift
    (measurableSet_evolveWedge_le h (t - s) (sub_pos.mpr hst) ξ b), hstat]

end FPPFluctuations.Landscape.Transition

end
