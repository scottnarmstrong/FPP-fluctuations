module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import FPPFluctuations.Landscape.Main.Rank.Square.SquareEnergy

/-! The maximal inequality for continuous paths sampled at deterministic times (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

private theorem finite_crossing (hM : Martingale M ℱ P) (S : Finset ℝ≥0)
    (hS : ∀ s ∈ S, s ≤ T) (ε : ℝ≥0) (B : Set Ω)
    (hB : ∀ᵐ w ∂P, ∀ s ≤ T, (ε : ℝ) ≤ |M s w| → w ∈ B) :
    (ε : ℝ≥0∞) * P {w | ∃ s ∈ S, (ε : ℝ) < |M s w|} ≤
      ENNReal.ofReal (∫ w in B, |M T w| ∂P) := by
  classical
  let A := insert T S
  let n := A.card - 1
  have hn : A.card = n + 1 := by
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨T, Finset.mem_insert_self _ _⟩)
    dsimp [n]
    omega
  let u := A.orderEmbOfFin hn
  have hu (i : Fin (n + 1)) : u i ∈ A := Finset.orderEmbOfFin_mem A hn i
  have hA (s : ℝ≥0) (hs : s ∈ A) : ∃ i, u i = s := by
    change s ∈ range u
    rw [Finset.range_orderEmbOfFin]
    exact hs
  have huT (i : Fin (n + 1)) : u i ≤ T := by
    rcases Finset.mem_insert.mp (hu i) with h | h
    · exact h.le
    · exact hS _ h
  have hulast : u (Fin.last n) = T := by
    obtain ⟨i, hi⟩ := hA T (Finset.mem_insert_self _ _)
    exact le_antisymm (huT _) (hi ▸ u.monotone (Fin.le_last i))
  let v (k : ℕ) : Fin (n + 1) := ⟨min k n, (min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩
  let r (k : ℕ) : ℝ≥0 := u (v k)
  have hr : Monotone r := fun _ _ h => u.monotone (min_le_min_right _ h)
  let G : Filtration ℕ m := ⟨fun k => ℱ (r k), fun _ _ h => ℱ.mono (hr h), fun k => ℱ.le _⟩
  have hdis : Martingale (fun k => M (r k)) G P :=
    ⟨fun k => hM.stronglyMeasurable _, fun _ _ h => hM.condExp_ae_eq (hr h)⟩
  have habs : Submartingale (fun k w => |M (r k) w|) G P := by
    convert hdis.submartingale.sup hdis.neg.submartingale using 1
    funext k w
    exact abs_eq_max_neg
  let D := {w | (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun k => |M (r k) w|)}
  have hsubset : {w | ∃ s ∈ S, (ε : ℝ) < |M s w|} ⊆ D := by
    rintro w ⟨s, hs, hε⟩
    obtain ⟨i, hi⟩ := hA s (Finset.mem_insert_of_mem hs)
    have hri : r i.val = s := by
      change u (v i.val) = s
      rw [show v i.val = i from Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)), hi]
    change (ε : ℝ) ≤ _
    rw [← hri] at hε
    exact hε.le.trans (Finset.le_sup' (fun k => |M (r k) w|) (Finset.mem_range.mpr i.isLt))
  have hrn : r n = T := by
    change u (v n) = T
    rw [show v n = Fin.last n from Fin.ext (min_self n), hulast]
  have hDB : D ≤ᵐ[P] B := by
    filter_upwards [hB] with w hw hDw
    change (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |M (r k) w|) at hDw
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun k => |M (r k) w|)
    exact hw _ (huT _) (hi ▸ hDw)
  calc
    _ ≤ (ε : ℝ≥0∞) * P D := mul_le_mul_right (measure_mono hsubset) _
    _ ≤ ENNReal.ofReal (∫ w in D, |M (r n) w| ∂P) :=
      maximal_ineq habs (fun k w => abs_nonneg _) n
    _ ≤ _ := by
      rw [hrn]
      exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set (hM.integrable T).abs.integrableOn
        (Eventually.of_forall fun _ => abs_nonneg _) hDB)

/-- A crossing bound for a continuous version of a martingale on a compact interval. -/
theorem rank_compact_martingale_crossing [CompactSpace (Icc (0 : ℝ≥0) T)]
    (hM : Martingale M ℱ P) {F : Ω → C(Icc (0 : ℝ≥0) T, ℝ)}
    (hF : ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) T, F w t = M t w) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {w | (ε : ℝ) < ‖F w‖} ≤
      ENNReal.ofReal (∫ w in {w | (ε : ℝ) ≤ ‖F w‖}, |M T w| ∂P) := by
  classical
  let B := {w | (ε : ℝ) ≤ ‖F w‖}
  have hB : ∀ᵐ w ∂P, ∀ s ≤ T, (ε : ℝ) ≤ |M s w| → w ∈ B := by
    filter_upwards [hF] with w hw s hs he
    let x : Icc (0 : ℝ≥0) T := ⟨s, bot_le, hs⟩
    have hx := (F w).norm_coe_le_norm x
    rw [hw x, Real.norm_eq_abs] at hx
    exact he.trans hx
  let _ : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let d := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) T)
  let S (n : ℕ) := (Finset.range n).image (fun i => (d i : ℝ≥0))
  let E (n : ℕ) := {w | ∃ s ∈ S n, (ε : ℝ) < |M s w|}
  have hS (n : ℕ) (s : ℝ≥0) (hs : s ∈ S n) : s ≤ T := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact (d i).property.2
  have hmono : Monotone E := by
    intro i j hij w
    rintro ⟨s, hs, he⟩
    exact ⟨s, Finset.image_subset_image (Finset.range_subset_range.mpr hij) hs, he⟩
  have hsubset : {w | (ε : ℝ) < ‖F w‖} ≤ᵐ[P] ⋃ n, E n := by
    filter_upwards [hF] with w hw he
    by_contra hn
    have hall (i : ℕ) : ‖F w (d i)‖ ≤ (ε : ℝ) := by
      rw [hw, Real.norm_eq_abs]
      apply le_of_not_gt
      intro hi
      apply hn
      exact mem_iUnion.mpr ⟨i + 1, (d i : ℝ≥0),
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), rfl⟩, hi⟩
    have hd := TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) T)
    have hclosed : IsClosed {x | ‖F w x‖ ≤ (ε : ℝ)} :=
      isClosed_le (F w).continuous.norm continuous_const
    have hsub : range d ⊆ {x | ‖F w x‖ ≤ (ε : ℝ)} := by
      rintro _ ⟨i, rfl⟩
      exact hall i
    have hc := (ContinuousMap.norm_le (F w) ε.coe_nonneg).mpr (fun x =>
      closure_minimal hsub hclosed (hd x))
    exact (not_le_of_gt he) hc
  refine (mul_le_mul_right (measure_mono_ae hsubset) _).trans ?_
  rw [hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le (fun n => finite_crossing hM (S n) (hS n) ε B hB)

omit [IsProbabilityMeasure P] in
private theorem rank_layercake_crossing_two {A Z : Ω → ℝ}
    (hA : Measurable A) (hAn : ∀ w, 0 ≤ A w)
    (hZ : Measurable Z) (hZn : ∀ w, 0 ≤ Z w) (hZi : Integrable Z P)
    (hcross : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal t * P {w | t ≤ A w} ≤
        ENNReal.ofReal (∫ w in {w | t ≤ A w}, Z w ∂P)) :
    (∫⁻ w, ENNReal.ofReal (A w ^ 2) ∂P) ≤
      ∫⁻ w, ENNReal.ofReal (2 * (Z w * A w)) ∂P := by
  let ν := P.withDensity (fun w => ENNReal.ofReal (Z w))
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hZi (Eventually.of_forall hZn)]
      exact ENNReal.ofReal_ne_top)
  have hc : Continuous (fun t : ℝ => 2 * t) := by fun_prop
  have hp (x : ℝ) : (∫ t in 0..x, (2 : ℝ) * t) = x ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    calc
      _ = 2 * ∫ t in 0..x, t ^ (1 : ℕ) := by simp only [pow_one]
      _ = _ := by rw [integral_pow]; ring
  have hq (x : ℝ) : (∫ _t in 0..x, (2 : ℝ)) = 2 * x := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_comm]
  have e₁ := lintegral_comp_eq_lintegral_meas_le_mul P (Eventually.of_forall hAn)
    hA.aemeasurable (g := fun t => 2 * t) (fun t _ => hc.intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact mul_nonneg (by norm_num) ht.le)
  have e₂ := lintegral_comp_eq_lintegral_meas_le_mul ν (Eventually.of_forall hAn)
    hA.aemeasurable (g := fun _ => 2) (fun t _ => continuous_const.intervalIntegrable 0 t)
    (Eventually.of_forall fun _ => by norm_num)
  simp_rw [hp] at e₁
  simp_rw [hq] at e₂
  rw [← show (∫⁻ w, ENNReal.ofReal ((2 : ℝ) * A w) ∂ν) =
      (∫⁻ w, ENNReal.ofReal (2 * (Z w * A w)) ∂P) by
    rw [lintegral_withDensity_eq_lintegral_mul P hZ.ennreal_ofReal (by fun_prop)]
    apply lintegral_congr
    intro w
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hZn w)]
    congr 1
    ring, e₁, e₂]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hcross] with t ht ht'
  have ht0 : 0 ≤ t := le_of_lt ht
  have hE : MeasurableSet {w | t ≤ A w} := measurableSet_le measurable_const hA
  rw [ofReal_integral_eq_lintegral_ofReal hZi.integrableOn (Eventually.of_forall hZn),
    ← withDensity_apply _ hE] at ht'
  rw [mul_comm (2 : ℝ) t, ENNReal.ofReal_mul ht0]
  calc
    _ = (ENNReal.ofReal t * P {w | t ≤ A w}) * ENNReal.ofReal 2 := by ac_rfl
    _ ≤ _ := mul_le_mul_left ht' _

/-- The expected squared compact maximum is bounded by four times the terminal second moment. -/
theorem rank_compact_martingale_integral_sq [CompactSpace (Icc (0 : ℝ≥0) T)]
    (hM : Martingale M ℱ P) {F : Ω → C(Icc (0 : ℝ≥0) T, ℝ)}
    (hF : ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) T, F w t = M t w)
    (hm : Measurable F) (h2F : MemLp (fun w => ‖F w‖) 2 P)
    (h2M : MemLp (M T) 2 P) :
    (∫ w, ‖F w‖ ^ 2 ∂P) ≤ 4 * ∫ w, M T w ^ 2 ∂P := by
  let A (w : Ω) := ‖F w‖
  let Z (w : Ω) := |M T w|
  have hA : Measurable A := hm.norm
  have hZ : Measurable Z := by
    simpa only [Z, Real.norm_eq_abs] using ((hM.stronglyMeasurable T).mono (ℱ.le T)).measurable.norm
  have hAn (w : Ω) : 0 ≤ A w := norm_nonneg _
  have hZn (w : Ω) : 0 ≤ Z w := abs_nonneg _
  have h2Z : MemLp Z 2 P := by simpa only [Z, Real.norm_eq_abs] using h2M.norm
  have hcross : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal t * P {w | t ≤ A w} ≤
        ENNReal.ofReal (∫ w in {w | t ≤ A w}, Z w ∂P) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      meas_le_ae_eq_meas_lt P (volume.restrict (Ioi (0 : ℝ))) A] with t ht he
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [he]
    let e : ℝ≥0 := ⟨t, ht0⟩
    change ENNReal.ofReal (e : ℝ) * P {w | (e : ℝ) < ‖F w‖} ≤ _
    rw [ENNReal.ofReal_coe_nnreal]
    exact rank_compact_martingale_crossing hM hF e
  have hL := rank_layercake_crossing_two hA hAn hZ hZn (hM.integrable T).abs hcross
  have hP (w : Ω) : 0 ≤ 2 * (Z w * A w) := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (rank_square_integral_sq h2F)
        (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal ((rank_square_integrable_mul h2Z h2F).const_mul 2)
        (Eventually.of_forall hP), integral_const_mul] at hL
  have hP' : 0 ≤ ∫ w, Z w * A w ∂P :=
    integral_nonneg (fun w => mul_nonneg (hZn w) (hAn w))
  have hL' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hP')).mp hL
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
    (Eventually.of_forall hZn) (Eventually.of_forall hAn) (by simpa using h2Z)
    (by simpa using h2F)
  simp only [Real.rpow_two, Z, sq_abs] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  let U := ∫ w, A w ^ 2 ∂P
  let V := ∫ w, M T w ^ 2 ∂P
  have hU : 0 ≤ U := integral_nonneg (fun _ => sq_nonneg _)
  have hV : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
  have hUV : U ≤ 2 * (√V * √U) :=
    hL'.trans (mul_le_mul_of_nonneg_left hH (by norm_num))
  change U ≤ 4 * V
  have hU' := Real.sq_sqrt hU
  have hV' := Real.sq_sqrt hV
  by_cases hu : √U = 0
  · have hU0 : U = 0 := by simpa only [hu, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hU'.symm
    rw [hU0]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hV
  · have hh : √U ≤ 2 * √V := by
      refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hu))
      calc
        √U * √U = U := by nlinarith only [hU']
        _ ≤ 2 * (√V * √U) := hUV
        _ = (2 * √V) * √U := by ring
    calc
      U = (√U) ^ 2 := hU'.symm
      _ ≤ (2 * √V) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
      _ = 4 * V := by nlinarith only [hV']

end FPPFluctuations.Landscape.Rank
