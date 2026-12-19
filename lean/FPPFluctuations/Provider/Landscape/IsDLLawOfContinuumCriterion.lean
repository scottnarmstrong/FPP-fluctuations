module

public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
import FPPFluctuations.Landscape.Main.Single.Action.Independence
import FPPFluctuations.Landscape.Main.Transition.Identify.Shift
import FPPFluctuations.Landscape.Main.Transition.Invert.LawProfile

/-! Provider for `FPPFluctuations.Landscape.isDLLaw_of_continuum_criterion` (A-K2, Theorem B;
landscape.tex lines 176–229 and 736–742).

The three clauses of `IsDLLaw`: increment independence from slab independence, metric
composition from the criterion, and the finite-wedge marginals: by stationarity the event over
`[s, t]` has the probability of the event over `[0, t - s]`, which is MQR's CDF by stopping,
unstopping and small-time inversion (§6.3). -/

public section

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape

theorem isDLLaw_of_continuum_criterion (μ : FieldLaw) (hμ : continuum_criterion μ) :
    IsDLLaw μ :=
  ⟨Single.criterion_increment_independent μ hμ.2.1, hμ.2.2.1,
    fun s t hst h _m ξ hξ b =>
      (Transition.measureReal_evolveWedge_shift μ hμ.1 h s t hst ξ b).trans
        (Transition.measureReal_evolveWedge_le_eq_mqrCdf μ hμ h (t - s) (sub_pos.mpr hst)
          ξ hξ b)⟩

end FPPFluctuations.Landscape.Provider

end
