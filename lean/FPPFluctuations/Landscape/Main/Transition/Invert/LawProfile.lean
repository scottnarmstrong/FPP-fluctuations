module

public import FPPFluctuations.Landscape.Main.Transition.Unstop.Terminal
import FPPFluctuations.Landscape.Main.Transition.Invert.Law
import FPPFluctuations.Landscape.Main.Transition.Stopped.Series

/-!
# The finite-dimensional laws of the profile

The profile at a positive time has MQR's transition CDFs as its finite-dimensional
distribution functions (landscape.tex lines 736–740): the conditional form applied to the
stopped Fredholm identity.
-/

public section

open MeasureTheory

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The finite-dimensional laws of the profile at a positive time are MQR's transition CDFs
(landscape.tex lines 736–740). -/
theorem measureReal_evolveWedge_le_eq_mqrCdf {m : ℕ} (μ : FieldLaw)
    (hμ : continuum_criterion μ) (f : FiniteWedge) (T : ℝ) (hT : 0 < T)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    (μ : Measure Field).real {K | ∀ i, evolveWedge K f 0 T hT (ξ i) ≤ b i} =
      mqrCdf f ⟨T, hT⟩ ξ hξ b :=
  measureReal_evolveWedge_le_eq_mqrCdf_of_inputs μ hμ f T hT ξ hξ b
    fun c η hη b' D hD => integral_stopped_barrierCdf μ hμ f c D T η hT hη hD ξ hξ b'

end FPPFluctuations.Landscape.Transition
