module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import FPPFluctuations.Landscape.Main.Single.Cubic.Diagonal
import FPPFluctuations.Landscape.Main.Single.Split.Finish

/-! The cubic diagonal limit from the analytic endpoint split. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem exists_single_cubic_diagonal_limit (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∃ ε > (0 : ℝ),
      TendstoLocallyUniformlyOn
        (fun (R : ℕ) p => ∫ w, singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
          (singleForwardMaximum t ht f univ w).toReal p ∂singleProductLaw μ W)
        (fun p => Complex.exp (t * (p.1 ^ 3 + p.2 ^ 3) / 3) *
          ∫ B, singleDiagonalIntegrand (wedgeRadius f) (B (-wedgeRadius f)) (B (wedgeRadius f))
            (centeredWedgeMaximum f B) p ∂(W : Measure C(ℝ, ℝ)))
        atTop (Metric.ball 0 ε) := by
  exact exists_single_cubic_diagonal_limit_of_inputs
    exists_single_endpoint_split μ hμ W hW t ht f

end FPPFluctuations.Landscape.Single

end
