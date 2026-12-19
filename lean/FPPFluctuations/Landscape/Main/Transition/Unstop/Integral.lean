module

public import FPPFluctuations.Landscape.Main.Transition.Unstop.Terminal
import FPPFluctuations.Landscape.Main.Transition.Stopped.Series

/-!
# eq:unstop

The terminal profile distribution function integrates to MQR's transition CDF at time
`T + η` (landscape.tex lines 732–736): the conditional form applied to the stopped Fredholm
identity.
-/

public section

open MeasureTheory

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- eq:unstop: on a field law satisfying the continuum criterion, with a parabola slope `c`
bounding the profiles through time `T` almost surely, the terminal profile distribution
function integrates to MQR's transition CDF at time `T + η` (landscape.tex lines 732–736). -/
theorem integral_terminalProfileCdf {m : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (T η : ℝ) (hT : 0 < T) (hη : 0 < η)
    (hc : ∀ᵐ K ∂(μ : Measure Field), K ∈ boundedEvolution f c T)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    ∫ K, terminalProfileCdf f c T hT ⟨η, hη⟩ ξ hξ b K ∂(μ : Measure Field) =
      mqrCdf f ⟨T + η, add_pos hT hη⟩ ξ hξ b :=
  integral_terminalProfileCdf_of_inputs μ hμ f c T η hT hη hc ξ hξ b
    fun D hD => integral_stopped_barrierCdf μ hμ f c D T η hT hη hD ξ hξ b

end FPPFluctuations.Landscape.Transition
