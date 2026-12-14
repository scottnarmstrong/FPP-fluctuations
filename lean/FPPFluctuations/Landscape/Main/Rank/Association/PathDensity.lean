module

public import KPZDirectedLandscape.Brownian.Glue.Law
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Ordered Brownian increments and their cumulative height law, as used at ls:466. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

/-- Heights obtained by adding each increment to the preceding height. -/
def rankCumulative : {n : ℕ} → ℝ → (Fin n → ℝ) → Fin n → ℝ
  | 0, _, _ => Fin.elim0
  | _ + 1, z, u =>
    Fin.cons (z + u 0) (rankCumulative (z + u 0) (fun i => u i.succ))

theorem rank_measurable_cumulative {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {z : Ω → ℝ} {u : Ω → Fin n → ℝ} (hz : Measurable z) (hu : Measurable u) :
    Measurable (fun ω => rankCumulative (z ω) (u ω)) := by
  induction n generalizing z with
  | zero =>
    exact measurable_pi_iff.mpr fun i => Fin.elim0 i
  | succ n ih =>
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases (hz.add (measurable_pi_iff.mp hu 0)) (fun j => ?_) i
    exact measurable_pi_iff.mp
      (ih (z := fun ω => z ω + u ω 0) (hz.add (measurable_pi_iff.mp hu 0))
        (measurable_pi_iff.mpr fun i => measurable_pi_iff.mp hu i.succ)) j

private theorem measurable_rankCumulative_fixed {n : ℕ} (z : ℝ) :
    Measurable (rankCumulative (n := n) z) :=
  rank_measurable_cumulative measurable_const measurable_id

/-- The product increment law, expressed in height coordinates. -/
noncomputable def rankHeightLaw {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0) (z : ℝ) :
    Measure (Fin n → ℝ) :=
  (Measure.pi fun i => gaussianReal (m * (T i : ℝ)) (2 * T i)).map (rankCumulative z)

instance rank_heightLaw_probability {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0) (z : ℝ) :
    IsProbabilityMeasure (rankHeightLaw m T z) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_rankCumulative_fixed z).aemeasurable).2
    inferInstance

theorem rank_measurable_cons {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {x : Ω → ℝ} {v : Ω → Fin n → ℝ} (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun ω => Fin.cons (α := fun _ => ℝ) (x ω) (v ω)) := by
  exact measurable_pi_iff.mpr fun i =>
    Fin.cases hx (fun j => measurable_pi_iff.mp hv j) i

/-- The height law as a measurable kernel in the starting height. -/
noncomputable def rankHeightKernel {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0) :
    Kernel ℝ (Fin n → ℝ) :=
  (Kernel.id.prod (Kernel.const ℝ
    (Measure.pi fun i => gaussianReal (m * (T i : ℝ)) (2 * T i)))).map
    (fun p => rankCumulative p.1 p.2)

theorem rank_heightKernel_apply {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0) (z : ℝ) :
    rankHeightKernel m T z = rankHeightLaw m T z := by
  ext A hA
  rw [rankHeightKernel, Kernel.map_apply' _ (rank_measurable_cumulative measurable_fst
    measurable_snd) _ hA, Kernel.id_prod_apply' _ _ (hA.preimage
      (rank_measurable_cumulative measurable_fst measurable_snd)), Kernel.const_apply,
    rankHeightLaw, Measure.map_apply (measurable_rankCumulative_fixed z) hA]
  rfl

instance rank_heightKernel_markov {n : ℕ} (m : ℝ) (T : Fin n → ℝ≥0) :
    IsMarkovKernel (rankHeightKernel m T) :=
  ⟨fun z => rank_heightKernel_apply m T z ▸ inferInstance⟩

theorem rank_lintegral_heightLaw_succ {n : ℕ} (m : ℝ) (T : Fin (n + 1) → ℝ≥0) (z : ℝ)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v ∂rankHeightLaw m T z) =
      ∫⁻ x, ∫⁻ v, F (Fin.cons x v) ∂rankHeightLaw m (fun i => T i.succ) x
        ∂gaussianReal (m * (T 0 : ℝ) + z) (2 * T 0) := by
  let G (i : Fin (n + 1)) := gaussianReal (m * (T i : ℝ)) (2 * T i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he := measurePreserving_piFinSuccAbove G 0
  let H (p : ℝ × (Fin n → ℝ)) :=
    F (Fin.cons (z + p.1) (rankCumulative (z + p.1) p.2))
  have hH : Measurable H := hF.comp (rank_measurable_cons (by fun_prop)
    (rank_measurable_cumulative (by fun_prop) measurable_snd))
  have heq (u : Fin (n + 1) → ℝ) : H (e u) = F (rankCumulative z u) := rfl
  change (∫⁻ v, F v ∂(Measure.pi G).map (rankCumulative z)) = _
  rw [lintegral_map hF (measurable_rankCumulative_fixed z)]
  simp_rw [← heq]
  rw [← lintegral_map hH e.measurable, he.map_eq, lintegral_prod H hH.aemeasurable]
  have htail (x : ℝ) : Measurable (fun v : Fin n → ℝ => F (Fin.cons x v)) :=
    hF.comp (rank_measurable_cons measurable_const measurable_id)
  have hM : Measurable (fun x => ∫⁻ v, F (Fin.cons x v)
      ∂rankHeightLaw m (fun i => T i.succ) x) := by
    simp_rw [rankHeightLaw, lintegral_map (htail _) (measurable_rankCumulative_fixed _)]
    exact (hF.comp (rank_measurable_cons measurable_fst
      (rank_measurable_cumulative measurable_fst measurable_snd))).lintegral_prod_right'
  rw [← gaussianReal_map_const_add z, lintegral_map hM (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [rankHeightLaw, lintegral_map (htail _) (measurable_rankCumulative_fixed (z + x))]
  rfl

/-- The time immediately preceding each observation, with initial time `s`. -/
def rankPreviousTime {n : ℕ} (s : ℝ) (t : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons s (fun i => t i.castSucc)

theorem rank_previousTime_lt {n : ℕ} {s : ℝ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) (hs : s < t 0) (i : Fin (n + 1)) : rankPreviousTime s t i < t i := by
  refine Fin.cases hs (fun j => ?_) i
  exact ht (Fin.castSucc_lt_succ (i := j))

private theorem ordered_cells_disjoint {n : ℕ} {s : ℝ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) :
    Pairwise fun i j => Disjoint (Ioo (rankPreviousTime s t i) (t i))
      (Ioo (rankPreviousTime s t j) (t j)) := by
  have ordered {i j : Fin (n + 1)} (h : i < j) : t i ≤ rankPreviousTime s t j := by
    revert h
    refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun k h => ht.monotone ?_) j
    exact Fin.le_castSucc_iff.mpr h
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.mpr fun _ hp hq => (hp.2.trans_le (ordered h)).not_gt hq.1
  · exact (Set.disjoint_left.mpr fun _ hp hq =>
      (hq.2.trans_le (ordered h)).not_gt hp.1)

private theorem cumulative_sub {n : ℕ} (z p : ℝ) (v : Fin (n + 1) → ℝ) :
    rankCumulative z (fun i => v i - rankPreviousTime p v i) = fun i => z + v i - p := by
  induction n generalizing z p with
  | zero =>
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    change z + (v 0 - p) = z + v 0 - p
    ring
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change z + (v 0 - p) = z + v 0 - p
      ring
    · change rankCumulative (z + (v 0 - p))
        (fun k => v k.succ - rankPreviousTime (v 0) (fun l => v l.succ) k) j =
          z + v j.succ - p
      rw [ih]
      ring

theorem rank_map_brownian_eq_heightLaw {n : ℕ} (m : ℝ)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0) (z : ℝ) :
    (Brownian.brownianLaw 2 m : Measure C(ℝ, ℝ)).map (fun B i => z + B (t i)) =
      rankHeightLaw m (fun i => Real.toNNReal (t i - rankPreviousTime 0 t i)) z := by
  let W := Brownian.brownianLaw 2 m
  have hW := Brownian.is_two_sided_brownian_brownianLaw 2 m
  let s := rankPreviousTime 0 t
  let X (i : Fin (n + 1)) (B : C(ℝ, ℝ)) := B (t i) - B (s i)
  have hm (i : Fin (n + 1)) : Measurable (X i) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hst i : s i < t i := rank_previousTime_lt ht ht₀ i
  have hind := hW.2.2 _ s t hst (ordered_cells_disjoint ht)
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hind
  have hcoord (i : Fin (n + 1)) : (W : Measure C(ℝ, ℝ)).map (X i) =
      gaussianReal (m * (Real.toNNReal (t i - s i) : ℝ)) (2 * Real.toNNReal (t i - s i)) := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hst i).le)]
    exact hW.2.1 (s i) (t i) (hst i)
  change (W : Measure C(ℝ, ℝ)).map (fun B i => X i B) =
    Measure.pi (fun i => (W : Measure C(ℝ, ℝ)).map (X i)) at hmap
  simp_rw [hcoord] at hmap
  rw [rankHeightLaw, ← hmap, Measure.map_map
    (measurable_rankCumulative_fixed z) (measurable_pi_iff.mpr hm)]
  apply Measure.map_congr
  filter_upwards [hW.1] with B hB
  have hX : (fun i => X i B) =
      fun i => B (t i) - rankPreviousTime (B 0) (fun j => B (t j)) i := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  change (fun i => z + B (t i)) = rankCumulative z (fun i => X i B)
  rw [hX, cumulative_sub, hB]
  exact funext fun _ => (sub_zero _).symm

end FPPFluctuations.Landscape.Rank
