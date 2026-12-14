module

public import FPPFluctuations.Landscape.Main.Lattice.Strip.Tail
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import KPZDirectedLandscape.FieldProbability.Moving.Mapping
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Moving finite vectors of strip rewards converge to evaluations of the limiting field.
This is the replacement used at ls:933 and ls:1046–1050. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun x : ℝ × ℝ × ℝ × ℝ => x.2.1)
    (g := fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2)
    (by fun_prop) (by fun_prop)).locallyCompactSpace

private theorem stencil_small_box (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (z₀ : R4up) : ∃ V ∈ 𝓝 z₀, ∃ B : ℤ, ∀ z ∈ V, ∀ i : Fin 4 → ℤ,
      latticeStencil n θ U i z ≠ 0 → ∀ j, i j ∈ Icc (-B) B := by
  let V := {z : R4up | |z.1.1 - z₀.1.1| < 1 ∧ |z.1.2.1 - z₀.1.2.1| < 1 ∧
    |z.1.2.2.1 - z₀.1.2.2.1| < 1 ∧ |z.1.2.2.2 - z₀.1.2.2.2| < 1}
  have hV : V ∈ 𝓝 z₀ := by
    apply IsOpen.mem_nhds
    · change IsOpen ({z : R4up | |z.1.1 - z₀.1.1| < 1} ∩
        ({z : R4up | |z.1.2.1 - z₀.1.2.1| < 1} ∩
        ({z : R4up | |z.1.2.2.1 - z₀.1.2.2.1| < 1} ∩
        {z : R4up | |z.1.2.2.2 - z₀.1.2.2.2| < 1})))
      exact (isOpen_lt (f := fun z : R4up => |z.1.1 - z₀.1.1|) (by fun_prop) continuous_const).inter
        ((isOpen_lt (f := fun z : R4up => |z.1.2.1 - z₀.1.2.1|) (by fun_prop) continuous_const).inter
          ((isOpen_lt (f := fun z : R4up => |z.1.2.2.1 - z₀.1.2.2.1|) (by fun_prop) continuous_const).inter
            (isOpen_lt (f := fun z : R4up => |z.1.2.2.2 - z₀.1.2.2.2|) (by fun_prop) continuous_const)))
    · simp [V]
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let T := ((n : ℕ) : ℝ) * (|z₀.1.2.1| + |z₀.1.2.2.2| + 1) + 1
  let B : ℤ := ⌈T + |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T + 1⌉
  refine ⟨V, hV, B, ?_⟩
  intro z hz i hi j
  have hb (j : Fin 4) :
      |(![((n : ℕ) : ℝ) * z.1.2.1, a * z.1.1 + (θ : ℝ) * i 0,
        ((n : ℕ) : ℝ) * z.1.2.2.2, a * z.1.2.2.1 + (θ : ℝ) * i 2] : Fin 4 → ℝ) j -
          i j| < 1 := by
    by_contra! h
    apply hi
    unfold latticeStencil
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact max_eq_left (sub_nonpos.mpr h)
  have bound {x y : ℝ} (h : |x - y| < 1) : |x| ≤ |y| + 1 := by
    have := abs_sub_abs_le_abs_sub x y
    linarith
  obtain ⟨hx, hs, hy, ht⟩ := hz
  have abs_i (q : Fin 4) (x : ℝ) (h : |x - (i q : ℝ)| < 1) : |(i q : ℝ)| ≤ |x| + 1 :=
    bound (by rwa [abs_sub_comm])
  have H0 : |(i 0 : ℝ)| ≤ T := by
    have h := abs_i 0 (((n : ℕ) : ℝ) * z.1.2.1) (hb 0)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ))] at h
    dsimp [T]
    nlinarith [bound hs, mul_le_mul_of_nonneg_left (bound hs) (by positivity : 0 ≤ ((n : ℕ) : ℝ)),
      mul_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ)) (abs_nonneg z₀.1.2.2.2)]
  have H2 : |(i 2 : ℝ)| ≤ T := by
    have h := abs_i 2 (((n : ℕ) : ℝ) * z.1.2.2.2) (hb 2)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ))] at h
    dsimp [T]
    nlinarith [bound ht, mul_le_mul_of_nonneg_left (bound ht) (by positivity : 0 ≤ ((n : ℕ) : ℝ)),
      mul_nonneg (by positivity : 0 ≤ ((n : ℕ) : ℝ)) (abs_nonneg z₀.1.2.1)]
  have Tnonneg : 0 ≤ T := by dsimp [T]; positivity
  have cap (u v : ℝ) (q r : Fin 4) (hu : |u| ≤ |v| + 1)
      (hv : |v| ≤ |z₀.1.1| + |z₀.1.2.2.1|) (hr : |(i r : ℝ)| ≤ T)
      (hq : |a * u + (θ : ℝ) * i r - i q| < 1) :
      |(i q : ℝ)| ≤ |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T + 1 := by
    refine (abs_i q _ hq).trans (add_le_add_left ((abs_add_le (a * u) ((θ : ℝ) * i r)).trans ?_) 1)
    rw [abs_mul a u, abs_mul (θ : ℝ) (i r)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left hv 1)) (abs_nonneg a))
      (mul_le_mul_of_nonneg_left hr (abs_nonneg (θ : ℝ)))
  have H1 := cap z.1.1 z₀.1.1 1 0 (bound hx) (le_add_of_nonneg_right (abs_nonneg _)) H0 (hb 1)
  have H3 := cap z.1.2.2.1 z₀.1.2.2.1 3 2 (bound hy) (le_add_of_nonneg_left (abs_nonneg _)) H2 (hb 3)
  have hB := Int.le_ceil (T + |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T + 1)
  change _ ≤ (B : ℝ) at hB
  have hbnd : |(i j : ℝ)| ≤ (B : ℝ) := by
    have hp : 0 ≤ |a| * (|z₀.1.1| + |z₀.1.2.2.1| + 1) + |(θ : ℝ)| * T := by positivity
    fin_cases j
    · change |(i 0 : ℝ)| ≤ _
      linarith only [H0, hB, hp]
    · change |(i 1 : ℝ)| ≤ _
      linarith only [H1, hB, Tnonneg]
    · change |(i 2 : ℝ)| ≤ _
      linarith only [H2, hB, hp]
    · change |(i 3 : ℝ)| ≤ _
      linarith only [H3, hB, Tnonneg]
  exact ⟨by exact_mod_cast (abs_le.mp hbnd).1, by exact_mod_cast (abs_le.mp hbnd).2⟩
private theorem measurable_strip_unrestricted_time (u v : Vertex 1) :
    Measurable (fun w : Config 1 => (passageTime w u v : ℝ)) := by
  let : Countable ((latticeGraph 1).Walk u v) :=
    SimpleGraph.Walk.support_injective.countable
  apply Measurable.coe_nnreal_real
  unfold passageTime
  apply Measurable.iInf
  intro p
  unfold walkCost
  induction p.darts with
  | nil => exact measurable_const
  | cons d ds ih => exact (measurable_pi_apply ⟨d.edge, d.edge_mem⟩).add ih

/-- The interpolated field is a Borel random element (landscape.tex lines 118–129). -/
private theorem measurable_strip_latticeField (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits) :
    Measurable (latticeField n g θ U) := by
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  obtain ⟨V, hV, B, hB⟩ := stencil_small_box n θ U z
  have support : (Function.support fun i => latticeStencil n θ U i z).Finite :=
    (Set.Finite.pi' fun _ : Fin 4 => finite_Icc (-B) B).subset
      (fun i hi => hB z (mem_of_mem_nhds hV) i hi)
  let value := fun (w : Config 1) (i : Fin 4 → ℤ) =>
    latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))
  change Measurable (fun w : Config 1 => ∑ᶠ i, latticeStencil n θ U i z * value w i)
  have heq (w : Config 1) : (∑ᶠ i, latticeStencil n θ U i z * value w i) =
      ∑ i ∈ support.toFinset, latticeStencil n θ U i z * value w i := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    change i ∈ support.toFinset
    rw [Set.Finite.mem_toFinset]
    exact fun h => hi (by simp [h])
  simp only [heq]
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  unfold value latticeReward
  exact (measurable_const.sub (measurable_strip_unrestricted_time _ _)).div_const _

private theorem strip_eventually_mem_box {p : ℕ+ → R4up} {q : R4up}
    (hp : Tendsto p atTop (𝓝 q)) :
    ∃ R T δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, p n ∈ latticeBox R T δ := by
  let R := |q.1.1| + |q.1.2.2.1| + 1
  let T := |q.1.2.1| + |q.1.2.2.2| + 1
  let δ := (q.1.2.2.2 - q.1.2.1) / 2
  have hq : q.1.2.1 < q.1.2.2.2 := q.2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨R, T, δ, hδ, hp.eventually ?_⟩
  have hx : ∀ᶠ x in 𝓝 q, |x.1.1| < R :=
    (show Continuous (fun x : R4up => |x.1.1|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by dsimp [R]; linarith only [abs_nonneg q.1.2.2.1])
  have hy : ∀ᶠ x in 𝓝 q, |x.1.2.2.1| < R :=
    (show Continuous (fun x : R4up => |x.1.2.2.1|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by dsimp [R]; linarith only [abs_nonneg q.1.1])
  have hs : ∀ᶠ x in 𝓝 q, |x.1.2.1| < T :=
    (show Continuous (fun x : R4up => |x.1.2.1|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by dsimp [T]; linarith only [abs_nonneg q.1.2.2.2])
  have ht : ∀ᶠ x in 𝓝 q, |x.1.2.2.2| < T :=
    (show Continuous (fun x : R4up => |x.1.2.2.2|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by dsimp [T]; linarith only [abs_nonneg q.1.2.1])
  have hg : ∀ᶠ x in 𝓝 q, δ < x.1.2.2.2 - x.1.2.1 :=
    continuousAt_const.eventually_lt
      (show Continuous (fun x : R4up => x.1.2.2.2 - x.1.2.1) by fun_prop).continuousAt
      (by dsimp [δ]; linarith)
  filter_upwards [hx, hy, hs, ht, hg] with x hx hy hs ht hg
  exact ⟨hx.le, hy.le, hs.le, ht.le, hg.le⟩

private theorem strip_tendsto_moving_eval {l : ℕ} {μn : ℕ+ → FieldLaw} {μ : FieldLaw}
    {p : ℕ+ → Fin l → R4up} {z : Fin l → R4up}
    (hp : ∀ e, Tendsto (fun n => p n e) atTop (𝓝 (z e)))
    (hμ : Tendsto μn atTop (𝓝 μ)) :
    Tendsto (fun n => (μn n).map (fun (K : Field) e => K (p n e))) atTop
      (𝓝 (μ.map (fun (K : Field) e => K (z e)))) := by
  let ev (x : Fin l → R4up) : C(Field, Fin l → ℝ) :=
    ⟨fun K e => K (x e), continuous_pi fun e => continuous_eval_const (x e)⟩
  let order := OrderIso.pnatIsoNat.symm
  let : PolishSpace Field := KPZDirectedLandscape.FieldProbability.polishSpace_continuousMap_real _
  rw [← order.map_atTop, tendsto_map'_iff]
  apply KPZDirectedLandscape.FieldProbability.tendsto_map_of_locallyUniformly_tendsto
    (hμ.comp order.tendsto_atTop) (fun n => ev (p (order n))) (ev z)
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdist : Continuous fun xf : (Fin l → R4up) × Field =>
      dist (ev z xf.2) (ev xf.1 xf.2) := by
    apply ((ev z).continuous.comp continuous_snd).dist
    exact continuous_pi fun e =>
      continuous_eval.comp (continuous_snd.prodMk ((continuous_apply e).comp continuous_fst))
  have hz : Tendsto p atTop (𝓝 z) := tendsto_pi_nhds.mpr hp
  refine (hz.comp order.tendsto_atTop).eventually
    (p := fun x => ∀ f ∈ K, dist (ev z f) (ev x f) < ε) ?_
  apply hK.eventually_forall_of_forall_eventually
  intro f _
  exact hdist.continuousAt.eventually_lt continuousAt_const (by simpa only [dist_self] using hε)

/-- The joint law of finitely many moving strip rewards has the nodal weak limit. -/
theorem km4_strip_vector_tendsto {l : ℕ}
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ)
    (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F) (_hg : IsTimeConstant P g.1)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+) (_hs : StrictMono subseq)
    (u v : ℕ+ → Fin l → Vertex 1) (h : ∀ n e, (u n e).1 + 2 ≤ (v n e).1) (z : Fin l → R4up) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    (∀ e, Tendsto (fun n => latticePairPoint (subseq n) (θ (subseq n)) (U (θ (subseq n)))
      (u n e) (v n e) (by have := h n e; omega)) atTop (𝓝 (z e))) →
    Tendsto (fun n => latticeLaw P (subseq n) g (θ (subseq n)) (U (θ (subseq n)))) atTop (𝓝 μ) →
    ∃ (_hf : Measurable (fun (K : Field) e => K (z e)))
      (_hs : ∀ n, Measurable (fun w e =>
        stripReward (subseq n) g (θ (subseq n)) (U (θ (subseq n))) w (u n e) (v n e) (h n e))),
      Tendsto (fun n => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        (fun w e => stripReward (subseq n) g (θ (subseq n)) (U (θ (subseq n))) w (u n e) (v n e) (h n e))) atTop
        (𝓝 (ProbabilityMeasure.map μ (fun K e => K (z e)))) := by
  intro U hp hμ
  let p n e := latticePairPoint (subseq n) (θ (subseq n)) (U (θ (subseq n)))
    (u n e) (v n e) (by have := h n e; omega)
  let W n := latticeField (subseq n) g (θ (subseq n)) (U (θ (subseq n)))
  let Z (K : Field) e := K (z e)
  let X n (w : Config 1) e := latticeReward (subseq n) g (θ (subseq n)) (U (θ (subseq n)))
    w (u n e) (v n e)
  let Y n (w : Config 1) e := stripReward (subseq n) g (θ (subseq n)) (U (θ (subseq n)))
    w (u n e) (v n e) (h n e)
  have hZ : Measurable Z := (continuous_pi fun e => continuous_eval_const (z e)).measurable
  have hY n : Measurable (Y n) :=
    measurable_pi_iff.mpr fun e => km4_measurable_stripReward _ _ _ _ _ _ _
  refine ⟨hZ, hY, ?_⟩
  have hW n : Measurable (W n) := measurable_strip_latticeField _ _ _ _
  let ev n (K : Field) e := K (p n e)
  have hev n : Measurable (ev n) :=
    (continuous_pi fun e => continuous_eval_const (p n e)).measurable
  have hnode n : ev n ∘ W n = X n := by
    funext w e
    exact km4_field_at_lattice_pair _ _ _ _ _ _ _ _
  have hX n : Measurable (X n) := hnode n ▸ (hev n).comp (hW n)
  have hXZ : TendstoInDistribution X atTop Z (fun _ => P) (μ : Measure Field) := by
    refine ⟨fun n => (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
    have hl := strip_tendsto_moving_eval (p := p) (z := z) hp hμ
    refine hl.congr fun n => ProbabilityMeasure.toMeasure_injective ?_
    change (P.map (W n)).map (ev n) = P.map (X n)
    rw [Measure.map_map (hev n) (hW n), hnode n]
  have hsub : Tendsto subseq atTop atTop := by
    let o := OrderIso.pnatIsoNat
    have ho := ((o.strictMono.comp _hs).comp o.symm.strictMono).tendsto_atTop
    simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
      o.symm.tendsto_atTop.comp (ho.comp o.tendsto_atTop)
  have hclose : TendstoInMeasure P (Y - X) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    let bad n e := {w : Config 1 | ε ≤ |Y n w e - X n w e|}
    have hbad (e : Fin l) : Tendsto (fun n => P (bad n e)) atTop (𝓝 0) := by
      obtain ⟨R, T, δ, hδ, hbox⟩ := strip_eventually_mem_box (hp e)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((km4_strip_replacement F P g ζ σ hσ hg₂ θ _hU _hP _hg R T δ (ε / 2) hδ
          (half_pos hε)).comp hsub) (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hbox] with n hn
      apply measure_mono
      intro w hw
      exact ⟨u n e, v n e, h n e, by have := h n e; omega, hn,
        (half_lt_self hε).trans_le hw⟩
    have hsum : Tendsto (fun n => ∑ e, P (bad n e)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ fun e _ => hbad e)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
    calc
      _ ≤ P (⋃ e, bad n e) := by
        apply measure_mono
        intro w hw
        apply mem_iUnion.mpr
        by_contra! hsmall
        exact (not_lt_of_ge hw) ((dist_pi_lt_iff hε).mpr fun e => by
          simpa only [Pi.sub_apply, Pi.zero_apply, Real.dist_eq, sub_zero] using (lt_of_not_ge (hsmall e) : |Y n w e - X n w e| < ε))
      _ ≤ _ := (measure_iUnion_le _).trans_eq (tsum_fintype _)
  exact (tendstoInDistribution_of_tendstoInMeasure_sub Y Z hXZ hclose
    (fun n => (hY n).aemeasurable)).tendsto

end FPPFluctuations.Landscape.Lattice
