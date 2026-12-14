module

public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The height-change objective under clipped opposite Brownian tilts (ls:369–374). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Real height-change objective under a deterministic continuous added path (ls:293, 372). -/
noncomputable def clippedTiltChange (t : ℝ) (ht : 0 < t) (R : ℕ) (lam : ℝ)
    (w : BrownianField) : EReal :=
  ⨆ z : ℝ, ((fieldAt w.1 0 t ht 0 z - w.2 z +
    2 * lam * max (-(R : ℝ)) (min z R) : ℝ) : EReal)

theorem measurable_clippedTiltChange (t : ℝ) (ht : 0 < t) (R : ℕ) (lam : ℝ) :
    Measurable (clippedTiltChange t ht R lam) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro z
  apply Continuous.lowerSemicontinuous
  apply continuous_coe_real_ereal.comp
  exact (((continuous_eval_const (⟨(0, 0, z, t), ht⟩ : R4up)).comp
    continuous_fst).sub ((continuous_eval_const z).comp continuous_snd)).add continuous_const

end FPPFluctuations.Landscape.Single

end
