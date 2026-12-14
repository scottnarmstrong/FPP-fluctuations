module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionLocal
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import Mathlib.Probability.Moments.Covariance
import FPPFluctuations.Landscape.Main.Rank.Short.Transfer
import FPPFluctuations.Landscape.Main.Rank.Bridge.Exhaustion
import FPPFluctuations.Landscape.Main.Rank.Bridge.TestLaws
import FPPFluctuations.Landscape.Main.Rank.Couple.Coupling
import FPPFluctuations.Landscape.Main.Rank.Reveal.BoundedTests
import FPPFluctuations.Landscape.Main.Rank.Reveal.Covariance
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.EquivFin

/-! The short-time swapped covariance estimate, Lemma 5.1 (ls:539–545). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem short_clipped_bound (a b : PositiveParameter) {A γ m : ℝ} (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ rankBarrierClass A γ m, ∀ g : C(ℝ, ℝ),
      (∀ y, |g y - h y| ≤ 1) → |(rankProfileTest a b g).toReal| ≤ B := by
  let f : C(ℝ, ℝ) := ⟨fun y => A + 1 - A⁻¹ * y ^ 2, by fun_prop⟩
  have hf := rank_profileTest_lt_top_of_upper_parabola a b (A + 1) A⁻¹
    (inv_pos.mpr (zero_lt_one.trans_le hA)) f (fun _ => le_rfl)
  refine ⟨(rankProfileTest a b f).toReal, ENNReal.toReal_nonneg, fun h hh g hg => ?_⟩
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono hf.ne
  apply rank_monotone_profileTest
  intro y
  have hu := hh.1 y
  have hd := (abs_le.mp (hg y)).2
  change g y ≤ A + 1 - A⁻¹ * y ^ 2
  rw [mul_comm, ← div_eq_mul_inv]
  linarith only [hu, hd]

private theorem short_indep_snd {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Q : ProbabilityMeasure (Ω × (Fin N → ℝ)))
    (hind : iIndepFun (fun i w => w.2 i) (Q : Measure (Ω × (Fin N → ℝ)))) :
    iIndepFun (fun i w => w i) (Q.map Prod.snd : Measure (Fin N → ℝ)) := by
  have hm (i : Fin N) : Measurable (fun w : Fin N → ℝ => w i) := measurable_pi_apply i
  have hp := hind.map_fun_eq_pi_map
    (fun i => ((hm i).comp measurable_snd).aemeasurable)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
  change (Q.map Prod.snd : Measure (Fin N → ℝ)).map id =
    Measure.pi (fun i => (Q.map Prod.snd : Measure (Fin N → ℝ)).map (fun w => w i))
  rw [Measure.map_id, ProbabilityMeasure.toMeasure_map]
  refine hp.trans (congrArg Measure.pi (funext fun i => ?_))
  exact (Measure.map_map (hm i) measurable_snd).symm

private theorem short_swap_budget {x y u v s s' ε D : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hx : |x - u| ≤ D) (hy : |y - v| ≤ D) (hs : |s - s'| ≤ D)
    (huv : |u - v| ≤ ε * s') : |x - y| ≤ ε * s + 3 * D := by
  have hs' : s' ≤ s + D := by linarith only [(abs_le.mp hs).1]
  have hD : 0 ≤ D := (abs_nonneg _).trans hx
  have hrev : |v - y| ≤ D := by rwa [abs_sub_comm]
  calc
    |x - y| ≤ |x - u| + |u - y| := by
      exact abs_sub_le x u y
    _ ≤ |x - u| + (|u - v| + |v - y|) := add_le_add le_rfl (abs_sub_le u v y)
    _ ≤ D + (ε * s' + D) := add_le_add hx (add_le_add huv hrev)
    _ ≤ ε * s + 3 * D := by
      have hh := mul_le_mul_of_nonneg_left hs' hε
      have hh' := mul_le_mul_of_nonneg_right hε₁ hD
      nlinarith only [hh, hh']

theorem rank_shortTime_covariance {p q : ℕ} (lam : Fin p → PositiveParameter)
    (nu : Fin q → PositiveParameter) (alpha : PositiveParameter)
    (hal : ∀ i, alpha.1 < (lam i).1) (han : ∀ j, alpha.1 < (nu j).1)
    (μ : FieldLaw) (hgeom : criterion_geometry μ) (hloc : criterion_local μ)
    (A γ m : ℝ) (hA : 1 ≤ A) (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ (ε : ℝ → ℝ) (C t₀ : ℝ), 0 < t₀ ∧ 0 ≤ C ∧ (∀ t > 0, 0 ≤ ε t) ∧
      Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ∀ h ∈ rankBarrierClass A γ m,
        let Z := fun a b K => (rankStepTest a b h t ht K).toReal
        (∀ a b, (∀ᵐ K ∂(μ : Measure Field), rankStepTest a b h t ht K < ∞) ∧
          MemLp (Z a b) 2 (μ : Measure Field)) ∧
        ∀ i j k l,
          |cov[Z (lam i) (nu j), Z (lam k) (nu l); (μ : Measure Field)] -
           cov[Z (lam i) (nu l), Z (lam k) (nu j); (μ : Measure Field)]| ≤
            ε t * cov[Z alpha alpha, Z alpha alpha; (μ : Measure Field)] + C * t ^ 2 := by
  classical
  let ι := (Fin p × Fin q) ⊕ Unit
  let e := Fintype.equivFin ι
  let a : ι → PositiveParameter := Sum.elim (fun ij => lam ij.1) (fun _ => alpha)
  let b : ι → PositiveParameter := Sum.elim (fun ij => nu ij.2) (fun _ => alpha)
  have moments := fun a b => rank_short_step_moments μ hgeom a b A γ m hA
  choose B₁ hB₁ htrue using fun j : ι => moments (a j) (b j)
  choose B₂ hB₂ hclip using fun j : ι =>
    short_clipped_bound (a j) (b j) (γ := γ) (m := m) hA
  let B := ∑ j : ι, (B₁ j + B₂ j)
  have hsum (j : ι) : B₁ j + B₂ j ≤ B :=
    Finset.single_le_sum (f := fun i => B₁ i + B₂ i)
      (fun i _ => add_nonneg (hB₁ i) (hB₂ i)) (Finset.mem_univ j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => add_nonneg (hB₁ j) (hB₂ j)
  obtain ⟨C₀, hC₀, hcouple⟩ :=
    rank_exists_shortTime_testCoupling (a ∘ e.symm) (b ∘ e.symm) μ hgeom hloc A γ m hA hγ hγ₁
  obtain ⟨D, t₁, hD, ht₁, hcouple⟩ := hcouple 2 (by norm_num)
  obtain ⟨δ, R, hR, hδ, hδlim, hcompare⟩ :=
    rank_reveal_covariance lam nu alpha hal han A γ m hA hγ hγ₁
  let radius (t : ℝ) := t ^ (γ / 8) + C₀ * t ^ ((1 : ℝ) / 4)
  have hrad {t : ℝ} (ht : 0 < t) : 0 < radius t :=
    add_pos (Real.rpow_pos_of_pos ht _) (mul_pos hC₀ (Real.rpow_pos_of_pos ht _))
  have hrpow (c : ℝ) (hc : 0 < c) : Tendsto (fun t : ℝ => t ^ c) (𝓝[>] 0) (𝓝 0) := by
    have hc₀ := (Real.continuousAt_rpow_const 0 c (.inr hc.le)).continuousWithinAt
      (s := Ioi (0 : ℝ))
    simpa only [ContinuousWithinAt, Real.zero_rpow hc.ne'] using hc₀
  have hradlim : Tendsto radius (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hrpow (γ / 8) (by positivity)).add (tendsto_const_nhds.mul (hrpow (1 / 4) (by norm_num)))
  have hradlim' : Tendsto radius (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hradlim, (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) from
      self_mem_nhdsWithin).mono fun _ ht => hrad ht⟩
  have hmodlim : Tendsto (δ ∘ radius) (𝓝[>] 0) (𝓝 0) := hδlim.comp hradlim'
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, radius t < R ∧ δ (radius t) < 1 :=
    (hradlim.eventually (gt_mem_nhds hR)).and (hmodlim.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨t₂, ht₂, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨δ ∘ radius, 3 * (4 * B * D), min 1 (min t₁ t₂), lt_min one_pos (lt_min ht₁ ht₂),
    by positivity, fun t ht => hδ _ (hrad ht), hmodlim, ?_⟩
  intro t ht htt h hh Z
  have htone : t ≤ 1 := htt.le.trans (min_le_left _ _)
  have ht₁' : t < t₁ := htt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht₂' : t < t₂ := htt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrsmall : radius t < R ∧ δ (radius t) < 1 := hsmall ⟨ht, ht₂'⟩
  refine ⟨fun a b => ?_, ?_⟩
  · obtain ⟨_, _, hpair⟩ := moments a b
    exact ⟨(hpair t ht htone h hh).1, (hpair t ht htone h hh).2.1⟩
  obtain ⟨N, z, Q, G, hmap, hind, hG, hmono, hclose, hlocal, herr⟩ :=
    hcouple t ht ht₁' h hh
  let P := (Q : Measure (Field × (Fin N → ℝ)))
  let P' := Q.map Prod.snd
  let U (a b : PositiveParameter) (w : Fin N → ℝ) := (rankProfileTest a b (G w)).toReal
  let X (j : ι) (w : Field × (Fin N → ℝ)) := Z (a j) (b j) w.1
  let Y (j : ι) (w : Field × (Fin N → ℝ)) := U (a j) (b j) w.2
  have hZmeas (a b : PositiveParameter) : Measurable (Z a b) :=
    (rank_short_step_measurable a b h t ht).ennreal_toReal
  have hUmeas (a b : PositiveParameter) : Measurable (U a b) :=
    rank_reveal_real_test_measurable hG a b
  have hX (j : ι) : MemLp (X j) 2 P := by
    have hj := (htrue j t ht htone h hh).2.1
    rw [← hmap] at hj
    exact hj.comp_of_map measurable_fst.aemeasurable
  have hNX (j : ι) : eLpNorm (X j) 2 P ≤ ENNReal.ofReal B := by
    change eLpNorm (Z (a j) (b j) ∘ Prod.fst) 2 P ≤ _
    rw [← eLpNorm_map_measure (hZmeas (a j) (b j)).aestronglyMeasurable
      measurable_fst.aemeasurable, hmap]
    exact (htrue j t ht htone h hh).2.2.trans
      (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (hB₂ j)).trans (hsum j)))
  have hd (w : Fin N → ℝ) (y : ℝ) : |G w y - h y| ≤ 1 :=
    (hclose w y).trans (Real.rpow_le_one ht.le htone (by positivity))
  have hYmeas (j : ι) : Measurable (Y j) := (hUmeas (a j) (b j)).comp measurable_snd
  have hNY (j : ι) : eLpNorm (Y j) 2 P ≤ ENNReal.ofReal B := by
    have hj : ∀ᵐ w ∂P, ‖Y j w‖ ≤ B := Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact (hclip j h hh (G w.2) (hd w.2)).trans
        ((le_add_of_nonneg_left (hB₁ j)).trans (hsum j))
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      (eLpNorm_le_of_ae_bound (p := 2) (hYmeas j).aestronglyMeasurable hj)
  have hY (j : ι) : MemLp (Y j) 2 P :=
    memLp_iff.mpr ((hNY j).trans_lt ENNReal.ofReal_lt_top)
  have herror (j : ι) : eLpNorm (Y j - X j) 2 P ≤ ENNReal.ofReal (D * t ^ 2) := by
    simpa only [X, Y, Z, U, P, Pi.sub_def, Function.comp_apply, Equiv.symm_apply_apply,
      Real.rpow_two] using herr (e j)
  have hcov (j k : ι) :
      |cov[Z (a j) (b j), Z (a k) (b k); (μ : Measure Field)] -
        cov[U (a j) (b j), U (a k) (b k); (P' : Measure (Fin N → ℝ))]| ≤
          4 * B * D * t ^ 2 := by
    have hx := covariance_map_fun (μ := P) (Z := Prod.fst)
      (hZmeas (a j) (b j)).aestronglyMeasurable
      (hZmeas (a k) (b k)).aestronglyMeasurable measurable_fst.aemeasurable
    have hy := covariance_map_fun (μ := P) (Z := Prod.snd)
      (hUmeas (a j) (b j)).aestronglyMeasurable
      (hUmeas (a k) (b k)).aestronglyMeasurable measurable_snd.aemeasurable
    rw [hmap] at hx
    change cov[U (a j) (b j), U (a k) (b k); (P' : Measure (Fin N → ℝ))] =
      cov[Y j, Y k; P] at hy
    rw [hx, hy, abs_sub_comm]
    simpa only [mul_assoc] using rank_short_covariance_transfer
      (hY j) (hX j) (hY k) (hX k) hB (mul_nonneg hD.le (sq_nonneg t))
      (hNX j) (hNY k) (herror j) (herror k)
  have hclose' (w : Fin N → ℝ) (y : ℝ) : |G w y - h y| ≤ radius t :=
    (hclose w y).trans (le_add_of_nonneg_right
      (mul_nonneg hC₀.le (Real.rpow_nonneg ht.le _)))
  have hlocal' (i : Fin N) (w w' : Fin N → ℝ) (he : ∀ j, j ≠ i → w j = w' j)
      (y : ℝ) (hy : radius t < |y - z i|) : G w y = G w' y :=
    hlocal i w w' he y ((le_add_of_nonneg_left (Real.rpow_nonneg ht.le _)).trans_lt hy)
  have hreveal := hcompare h hh (radius t) ⟨hrad ht, hrsmall.1⟩ N z P' G
    (short_indep_snd Q hind) hG hmono hclose' hlocal'
  intro i j k l
  let ref : ι := Sum.inr ()
  have hfinal := short_swap_budget (hδ _ (hrad ht)) hrsmall.2.le
    (hcov (Sum.inl (i, j)) (Sum.inl (k, l)))
    (hcov (Sum.inl (i, l)) (Sum.inl (k, j))) (hcov ref ref) (hreveal i j k l)
  simpa only [a, b, ref, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_assoc] using hfinal

end FPPFluctuations.Landscape.Rank
