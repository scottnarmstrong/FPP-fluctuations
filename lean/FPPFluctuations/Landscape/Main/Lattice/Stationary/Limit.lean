module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import KPZDirectedLandscape.Frozen.Defs.ShiftField
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import KPZDirectedLandscape.FieldProbability.Moving.Mapping
import KPZDirectedLandscape.FieldProbability.Weak.Polish

/-! Stationarity of subsequential limits of the lattice field (ls:933). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

private def stationaryShiftPoint (p : ℝ × ℝ) (z : R4up) : R4up :=
  ⟨(z.1.1 + p.1, z.1.2.1 + p.2, z.1.2.2.1 + p.1, z.1.2.2.2 + p.2),
    add_lt_add_left z.2 p.2⟩

private theorem stationary_marginal_map_shift {m : ℕ} (p : ℝ × ℝ) (z : Fin m → R4up)
    (ν : FieldLaw) :
    fieldMarginal z (ν.map (shiftField p.1 p.2)) =
      fieldMarginal (fun i => stationaryShiftPoint p (z i)) ν := by
  have hS : Measurable (shiftField p.1 p.2) := (ContinuousMap.continuous_precomp _).measurable
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_fieldMarginal, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_fieldMarginal_eval z) hS, toMeasure_fieldMarginal]
  rfl

private theorem stationary_marginal_tendsto {m : ℕ} (z : Fin m → R4up)
    {νn : ℕ → FieldLaw} {ν : FieldLaw} (hν : Tendsto νn atTop (𝓝 ν))
    {p : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => fieldMarginal (fun i => stationaryShiftPoint (p n) (z i)) (νn n))
      atTop (𝓝 (fieldMarginal (fun i => stationaryShiftPoint q (z i)) ν)) := by
  let : PolishSpace Field := polishSpace_continuousMap_real _
  let ev (r : ℝ × ℝ) : C(Field, Fin m → ℝ) :=
    ⟨fun K i => K (stationaryShiftPoint r (z i)), continuous_fieldMarginal_eval _⟩
  apply tendsto_map_of_locallyUniformly_tendsto hν (fun n => ev (p n)) (ev q)
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have heval : Continuous (fun rK : (ℝ × ℝ) × Field => ev rK.1 rK.2) := by
    refine continuous_pi fun i => continuous_eval.comp (continuous_snd.prodMk ?_)
    fun_prop
  have hdist : Continuous (fun rK : (ℝ × ℝ) × Field =>
      dist (ev q rK.2) (ev rK.1 rK.2)) :=
    ((ev q).continuous.comp continuous_snd).dist heval
  refine hp.eventually (p := fun r => ∀ f ∈ K, dist (ev q f) (ev r f) < ε) ?_
  apply hK.eventually_forall_of_forall_eventually
  intro f _
  exact hdist.continuousAt.eventually_lt continuousAt_const (by simpa only [dist_self] using hε)

/-- Every subsequential weak limit is invariant under simultaneous space-time translations. -/
theorem km4_limit_stationary
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    ∀ a b : ℝ, (μ : Measure Field).map (shiftField a b) = (μ : Measure Field) := by
  intro a b
  let o := OrderIso.pnatIsoNat
  let n : ℕ → ℕ+ := subseq ∘ o.symm
  let v : ℕ → Slope := θ ∘ n
  let U (j : ℕ) := latticeUnits g σ (v j) (hσ.2.1 (v j)) (hg₂ (v j))
  let μn (j : ℕ) := latticeLaw P (n j) g (v j) (U j)
  let p (j : ℕ) := km4RoundedShift (n j) (v j) (U j) a b
  have hμn : Tendsto μn atTop (𝓝 μ) := _hl.comp o.symm.tendsto_atTop
  have hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    have hn' : StrictMono (fun j => (n j : ℕ)) := fun i j hij =>
      (PNat.coe_lt_coe _ _).2 (_hs (o.symm.strictMono hij))
    exact hn'.tendsto_atTop
  obtain ⟨c, _, hc, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  have hp : Tendsto p atTop (𝓝 (a, b)) :=
    km4_rounded_shift_tendsto hn hc (fun j => (hbounds (v j)).1) a b
  have hshift (j : ℕ) : (μn j).map (shiftField (p j).1 (p j).2) = μn j :=
    km4_latticeLaw_map_shift _hP (n j) g (v j) (U j)
      (roundedLatticeVertex (n j) (v j) (U j) a b)
  have heq : μ.map (shiftField a b) = μ := by
    apply eq_of_fieldMarginal_eq_on_dense (D := Set.univ) dense_univ
    intro m z
    let x := fun i => (z i : R4up)
    rw [stationary_marginal_map_shift (a, b) x]
    have hfixed : Tendsto (fun j => fieldMarginal x (μn j)) atTop (𝓝 (fieldMarginal x μ)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μn μ hμn
        (continuous_fieldMarginal_eval x)
    refine tendsto_nhds_unique (stationary_marginal_tendsto x hμn hp) (hfixed.congr ?_)
    intro j
    rw [← stationary_marginal_map_shift, hshift j]
  exact congrArg ProbabilityMeasure.toMeasure heq

end FPPFluctuations.Landscape.Lattice
