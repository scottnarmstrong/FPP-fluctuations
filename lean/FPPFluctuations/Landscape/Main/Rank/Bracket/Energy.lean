module

public import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Martingale.Basic
import FPPFluctuations.Landscape.Main.Single.Class.Membership
import FPPFluctuations.Landscape.Main.Single.Class.Compact
import FPPFluctuations.Landscape.Main.Rank.Partition.Transform
import FPPFluctuations.Landscape.Main.Rank.Square.Orthogonal
import KPZDirectedLandscape.Defs.DirectedLawLemmas
import Mathlib.MeasureTheory.Function.L2Space

/-! Compact-class localization and the uniform conditional square-increment budget (ls:610–616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem bracket_barrierClass_mono {A B γ m : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    rankBarrierClass A γ m ⊆ rankBarrierClass B γ m := by
  intro h hh
  refine ⟨fun x => (hh.1 x).trans ?_, fun k => (hh.2 k).trans ?_⟩
  · exact sub_le_sub hAB (div_le_div_of_nonneg_left (sq_nonneg _) hA hAB)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (by positivity) _))

/-- One compact Hölder class can be fixed outside a set of arbitrarily small measure,
simultaneously along every left endpoint in a countable family of grids. -/
theorem rank_bracket_good_event (μ : FieldLaw) (hgeom : criterion_geometry μ)
    (f : FiniteWedge) {δ T : ℝ≥0} (hδ : 0 < δ) (hδT : δ < T)
    (s : ∀ n : ℕ, Fin (n + 1) → ℝ≥0)
    (hs : ∀ n i, δ ≤ s n i ∧ s n i ≤ T) :
    ∃ γ m : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ η > (0 : ℝ),
      ∃ (A : ℝ) (G : Set Field), 1 ≤ A ∧ (μ : Measure Field).real Gᶜ < η ∧
        ∀ K ∈ G, ∀ n i,
          evolveWedgeProfile f 0 (s n i) (hδ.trans_le (hs n i).1) K ∈ rankBarrierClass A γ m := by
  obtain ⟨γ, m, hγ, hγ₁, hclasses⟩ := Single.ae_evolveWedgeProfile_mem_holderClass μ hgeom
  refine ⟨γ, m, hγ, hγ₁, ?_⟩
  intro η hη
  let G (N : ℕ) : Set Field := ⋂ n, ⋂ i : Fin (n + 1),
    (evolveWedgeProfile f 0 (s n i) (hδ.trans_le (hs n i).1)) ⁻¹'
      rankBarrierClass (N + 1) γ m
  have hG (N : ℕ) : MeasurableSet (G N) := by
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => ?_
    have hN : 1 ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    rw [rankBarrierClass_eq_holderClass ⟨N + 1, hN⟩]
    exact (continuous_evolveWedgeProfile f 0 (s n i)
      (hδ.trans_le (hs n i).1)).measurable
      (Single.isCompact_single_holderClass _ γ m hγ).isClosed.measurableSet
  have hmono : Monotone G := by
    intro N P hNP K hK
    simp only [G, Set.mem_iInter, Set.mem_preimage] at hK ⊢
    exact fun n i => bracket_barrierClass_mono (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hNP) 1) (hK n i)
  have hfull : ∀ᵐ K ∂(μ : Measure Field), K ∈ ⋃ N, G N := by
    filter_upwards [hclasses f δ T hδ hδT] with K hK
    obtain ⟨A, hA⟩ := hK
    obtain ⟨N, hN⟩ := exists_nat_gt A.1
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    simp only [G, Set.mem_iInter, Set.mem_preimage]
    intro n i
    exact bracket_barrierClass_mono (zero_lt_one.trans_le A.property)
      (hN.le.trans (le_add_of_nonneg_right zero_le_one))
      (hA (s n i) (hδ.trans_le (hs n i).1) (hs n i).1 (hs n i).2)
  have hnull : (μ : Measure Field) (⋂ N, (G N)ᶜ) = 0 := by
    rw [← Set.compl_iUnion]
    exact ae_iff.mp hfull
  have hlim : Tendsto (fun N => (μ : Measure Field).real (G N)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := (μ : Measure Field))
      (fun N => (hG N).compl.nullMeasurableSet)
      (fun N P hNP => Set.compl_subset_compl.mpr (hmono hNP))
      ⟨0, measure_ne_top _ _⟩
    rw [hnull] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  refine ⟨N + 1, G N, le_add_of_nonneg_left (Nat.cast_nonneg N), hN, ?_⟩
  intro K hK
  simpa only [G, Set.mem_iInter, Set.mem_preimage] using hK

/-- Conditional square-increment energy along a deterministic grid. -/
@[expose] noncomputable def rankBracketEnergy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (X : ℝ≥0 → Ω → ℝ)
    {n : ℕ} (u : Fin (n + 1) → ℝ≥0) (w : Ω) : ℝ :=
  ∑ i : Fin n, P[(fun v => (X (u i.succ) v - X (u i.castSucc) v)^2) | ℱ (u i.castSucc)] w

theorem rank_bracket_energy_budget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    {T : ℝ≥0} (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {a b : ℝ≥0} {n : ℕ} {u : Fin (n + 1) → ℝ≥0}
    (hu : Monotone u) (hfirst : u 0 = a) (hlast : u (Fin.last n) = b) (hb : b ≤ T) :
    Integrable (rankBracketEnergy P ℱ X u) P ∧
      (∀ᵐ w ∂P, 0 ≤ rankBracketEnergy P ℱ X u w) ∧
      (∫ w, rankBracketEnergy P ℱ X u w ∂P) = ∫ w, (X b w - X a w)^2 ∂P := by
  classical
  let C (i : Fin n) := P[(fun v => (X (u i.succ) v - X (u i.castSucc) v)^2) | ℱ (u i.castSucc)]
  have hC : ∀ i, Integrable (C i) P := fun _ => integrable_condExp
  refine ⟨integrable_finsetSum _ (fun i _ => hC i), ?_, ?_⟩
  · have h : ∀ᵐ w ∂P, ∀ i, 0 ≤ C i w := ae_all_iff.mpr fun i =>
      condExp_nonneg (Eventually.of_forall fun w => sq_nonneg _)
    exact h.mono fun w hw => Finset.sum_nonneg fun i _ => hw i
  · change (∫ w, ∑ i, C i w ∂P) = _
    rw [integral_finsetSum _ (fun i _ => hC i)]
    simp_rw [C, integral_condExp (ℱ.le _)]
    have hval (i : Fin (n + 1)) : MemLp (X (u i)) 4 P :=
      rank_square_memLp_eval hX hcont hmax ((hu (Fin.le_last i)).trans (hlast ▸ hb))
    have horth := rank_partition_transform_orthogonal hX hu hval
      (fun _ _ => 1) (fun _ => stronglyMeasurable_const) (fun _ => memLp_const _)
    simp only [one_mul] at horth
    rw [← horth]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => congrArg (fun x : ℝ => x^2) ?_
    rw [Finset.sum_sub_distrib, ← hfirst, ← hlast]
    have hs := Fin.sum_univ_succ (fun i => X (u i) w)
    have hc := Fin.sum_univ_castSucc (fun i => X (u i) w)
    linarith only [hs, hc]

/-- A vanishing modulus times bounded-mean energy tends to zero in probability,
even when the bound holds only on events that exhaust the probability space. -/
theorem rank_bracket_tendsto_of_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {D E : ℕ → Ω → ℝ} {B : ℝ}
    (hint : ∀ n, Integrable (E n) P) (hE : ∀ n, ∀ᵐ w ∂P, 0 ≤ E n w)
    (hB : ∀ n, (∫ w, E n w ∂P) ≤ B)
    (hbound : ∀ η > (0 : ℝ), ∃ (G : Set Ω) (e c : ℕ → ℝ), P.real Gᶜ < η ∧
      Tendsto e atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ w ∂P, w ∈ G → |D n w| ≤ e n * E n w + c n) :
    TendstoInMeasure P D atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun x hx => Eventually.of_forall fun n => hx.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  obtain ⟨G, e, c, hG, he, hc, hbound⟩ := hbound (η / 2) (by positivity)
  let L : ℝ := 2 * (max B 0 + 1) / η
  have hL : 0 < L := by dsimp [L]; positivity
  have hMarkov (n : ℕ) : P.real {w | L ≤ E n w} < η / 2 := by
    have hLT : L * (η / 2) = max B 0 + 1 := by dsimp [L]; field_simp
    apply lt_of_mul_lt_mul_left _ hL.le
    rw [hLT]
    have h := (mul_meas_ge_le_integral_of_nonneg (hE n) (hint n) L).trans (hB n)
    exact h.trans_lt ((le_max_left B 0).trans_lt (lt_add_one _))
  filter_upwards [hbound,
    he.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * L) by positivity)),
    hc.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with n hn hen hcn
  have hsub : {w | ε ≤ ‖D n w - 0‖} ≤ᵐ[P] (Gᶜ ∪ {w | L ≤ E n w}) := by
    filter_upwards [hn, hE n] with w hw hw₀ hmem
    by_contra hbad
    have hg : w ∈ G := by
      by_contra h; exact hbad (Or.inl h)
    have hl : E n w < L := lt_of_not_ge fun h => hbad (Or.inr h)
    have hmul := mul_le_mul hen.le hl.le hw₀ (by positivity : 0 ≤ ε / (2 * L))
    have hprod : ε / (2 * L) * L = ε / 2 := by field_simp
    rw [hprod] at hmul
    have hh := hw hg
    change ε ≤ ‖D n w - 0‖ at hmem
    rw [sub_zero, Real.norm_eq_abs] at hmem
    linarith only [hmem, hh, hmul, hcn]
  have hle : P.real {w | ε ≤ ‖D n w - 0‖} ≤ P.real (Gᶜ ∪ {w | L ≤ E n w}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact (hle.trans (measureReal_union_le _ _)).trans_lt (by linarith only [hG, hMarkov n])

end FPPFluctuations.Landscape.Rank
