module

public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
import KPZDirectedLandscape.FieldProbability.Moving.Mapping
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.Compact

/-! Compact slice maxima are jointly continuous in the field and the ordered
endpoints. Open inequalities for these readouts pass through the moving grid. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The spatial endpoints and three strictly ordered times, in order (x,s,u,y,t). -/
abbrev ComposePoint := {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2.2}

/-- The whole crossing along the outer endpoints. -/
def composeWhole (K : Field) (p : ComposePoint) : ℝ :=
  fieldAt K p.1.2.1 p.1.2.2.2.2 (p.2.1.trans p.2.2) p.1.1 p.1.2.2.2.1

/-- The sum of the two crossings through the transverse coordinate `z`. -/
def composeThrough (K : Field) (p : ComposePoint) (z : ℝ) : ℝ :=
  fieldAt K p.1.2.1 p.1.2.2.1 p.2.1 p.1.1 z +
    fieldAt K p.1.2.2.1 p.1.2.2.2.2 p.2.2 z p.1.2.2.2.1

/-- The maximum over a compact interval of intermediate positions. -/
noncomputable def composeMaximum (R : ℝ) (K : Field) (p : ComposePoint) : ℝ :=
  sSup (composeThrough K p '' Icc (-R) R)

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

theorem km4_continuous_compose_whole :
    Continuous (fun a : ComposePoint × Field => composeWhole a.2 a.1) := by
  apply continuous_eval.comp (continuous_snd.prodMk _)
  apply Continuous.subtype_mk
  fun_prop

theorem km4_continuous_compose_through :
    Continuous (fun a : (ComposePoint × Field) × ℝ => composeThrough a.1.2 a.1.1 a.2) := by
  unfold composeThrough fieldAt
  apply Continuous.add
  all_goals
    apply continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk _)
    apply Continuous.subtype_mk
    fun_prop

theorem km4_continuous_compose_maximum (R : ℝ) :
    Continuous (fun a : ComposePoint × Field => composeMaximum R a.2 a.1) :=
  isCompact_Icc.continuous_sSup km4_continuous_compose_through

theorem km4_compose_maximum_attained (K : Field) (p : ComposePoint) {R : ℝ} (hR : 0 ≤ R) :
    ∃ z ∈ Icc (-R) R, composeMaximum R K p = composeThrough K p z ∧
      ∀ b ∈ Icc (-R) R, composeThrough K p b ≤ composeThrough K p z :=
  isCompact_Icc.exists_sSup_image_eq_and_ge ⟨0, by constructor <;> linarith⟩
    (km4_continuous_compose_through.comp (.prodMk_right (p, K))).continuousOn

/-- Transfer a strict violation bound for a jointly continuous, moving readout. -/
theorem km4_compose_moving_violation {X : Type*} [TopologicalSpace X]
    {νn : ℕ → FieldLaw} {ν : FieldLaw} (hν : Tendsto νn atTop (𝓝 ν))
    {p : ℕ → X} {q : X} (hp : Tendsto p atTop (𝓝 q))
    {f : X × Field → ℝ} (hf : Continuous f) {B : ℝ≥0∞}
    (hB : ∀ᶠ j in atTop, (νn j : Measure Field) {K | 0 < f (p j, K)} ≤ B) :
    (ν : Measure Field) {K | 0 < f (q, K)} ≤ B := by
  let : PolishSpace Field := polishSpace_continuousMap_real _
  let ev (x : X) : C(Field, ℝ) := ⟨fun K => f (x, K), hf.comp (.prodMk_right x)⟩
  have hmap : Tendsto (fun j => (νn j).map (ev (p j))) atTop (𝓝 (ν.map (ev q))) := by
    apply tendsto_map_of_locallyUniformly_tendsto hν
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hdist : Continuous fun xf : X × Field => dist (ev q xf.2) (f xf) :=
      ((ev q).continuous.comp continuous_snd).dist hf
    refine hp.eventually (p := fun x => ∀ K₀ ∈ K, dist (ev q K₀) (ev x K₀) < ε) ?_
    apply hK.eventually_forall_of_forall_eventually
    intro K _
    exact hdist.continuousAt.eventually_lt continuousAt_const (by
      change dist (f (q, K)) (f (q, K)) < ε
      simpa only [dist_self] using hε)
  have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmap hopen
  rw [ProbabilityMeasure.map_apply' ν (ev q).continuous.measurable.aemeasurable
    hopen.measurableSet] at hlim
  refine hlim.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [hB] with j hj
  rw [ProbabilityMeasure.map_apply' _ (ev (p j)).continuous.measurable.aemeasurable
    hopen.measurableSet]
  exact hj

end FPPFluctuations.Landscape.Lattice
