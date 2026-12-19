module

public import FPPFluctuations.Landscape.InitialProfiles.Truncated
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! On a field with a parabolic upper envelope the variational formula is attained, its maximizing
starts are bounded uniformly on compact sets of destinations, and the truncated suprema converge
locally uniformly to it (landscape.tex lines 1097–1103). -/

public section

open Set Filter
open scoped Topology

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape

/-- A linear allowance and a quadratic loss, uniform over the durations in `(0, N]`. -/
@[expose] def HasProfileEnvelope (K : Field) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ A B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ (r : ℝ) (hr : 0 < r), r ≤ N →
    ∀ x y : ℝ, fieldAt K 0 r hr x y ≤ A + B * |x| - c * (x - y) ^ 2

/-- Starts outside a compact interval are beaten by the start `0`, uniformly on compact sets
of destinations. -/
theorem exists_start_localization {f : C(ℝ, ℝ)} (hf : ∃ C : ℝ, ∀ x, f x ≤ C * (1 + |x|))
    {K : Field} (hK : HasProfileEnvelope K) {Q : Set (ℝ × Ioi (0 : ℝ))} (hQ : IsCompact Q) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ Q, ∀ x, R < |x| →
      profileObjective f K p x ≤ profileObjective f K p 0 := by
  obtain ⟨C, hC⟩ := hf
  have hcont : Continuous fun p : ℝ × Ioi (0 : ℝ) => profileObjective f K p 0 :=
    (continuous_profileObjective f).comp (by fun_prop : Continuous fun p => ((K, p), (0 : ℝ)))
  obtain ⟨L, hL⟩ := (hQ.image hcont).bddBelow
  obtain ⟨M, hM⟩ := (hQ.image (by fun_prop : Continuous fun p : ℝ × Ioi (0 : ℝ) => |p.1|)).bddAbove
  obtain ⟨T, hT⟩ := (hQ.image
    (by fun_prop : Continuous fun p : ℝ × Ioi (0 : ℝ) => (p.2 : ℝ))).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max T 0)
  have hN₀ : 0 < N := by exact_mod_cast (le_max_right T 0).trans_lt hN
  obtain ⟨A, B, c, hB, hc, henv⟩ := hK N hN₀
  let M' := max M 0
  let D := |C| + B + 2 * c * M'
  let E := |C| + |A| + |L|
  refine ⟨max 1 ((D + E) / c), le_max_of_le_left zero_le_one, fun p hp x hx => ?_⟩
  have hx₁ : 1 ≤ |x| := (le_max_left _ _).trans hx.le
  have hx₂ : D + E < c * |x| := by
    have := (le_max_right 1 _).trans_lt hx
    rwa [div_lt_iff₀ hc, mul_comm] at this
  have hy : |p.1| ≤ M' := (hM (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  have ht : (p.2 : ℝ) ≤ N := ((hT (mem_image_of_mem _ hp)).trans (le_max_left _ _)).trans hN.le
  have hlow : L ≤ profileObjective f K p 0 := hL (mem_image_of_mem _ hp)
  have hup := henv p.2 p.2.2 ht x p.1
  have hfx : f x ≤ |C| * (1 + |x|) :=
    (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hcross : x * p.1 ≤ |x| * M' :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have hsq : |x| ^ 2 - 2 * (|x| * M') ≤ (x - p.1) ^ 2 := by
    rw [sq_abs]
    nlinarith only [hcross, sq_nonneg p.1]
  have hsq' := mul_le_mul_of_nonneg_left hsq hc.le
  have hquad : (D + E) * |x| ≤ c * |x| * |x| :=
    mul_le_mul_of_nonneg_right hx₂.le (abs_nonneg _)
  have hE : E ≤ E * |x| := le_mul_of_one_le_right (by positivity) hx₁
  refine le_trans ?_ hlow
  change f x + _ ≤ L
  dsimp only [D, E] at hquad hE
  nlinarith only [hup, hfx, hsq', hquad, hE, le_abs_self A, neg_abs_le L]

/-- The variational formula defines a continuous profile. It is the locally uniform limit
of the truncated suprema. -/
theorem exists_variational_profile {f : C(ℝ, ℝ)} (hf : ∃ C : ℝ, ∀ x, f x ≤ C * (1 + |x|))
    {K : Field} (hK : HasProfileEnvelope K) :
    ∃ H : C(ℝ × Ioi (0 : ℝ), ℝ), (∀ p, IsGreatest (range (profileObjective f K p)) (H p)) ∧
      Tendsto (fun R : ℕ => truncProfile f R K) atTop (𝓝 H) := by
  have hloc (Q : Set (ℝ × Ioi (0 : ℝ))) (hQ : IsCompact Q) : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ p ∈ Q,
      ∀ R, R₀ ≤ R → IsGreatest (range (profileObjective f K p)) (truncProfile f R K p) := by
    obtain ⟨R₀, hR₀, h⟩ := exists_start_localization hf hK hQ
    refine ⟨R₀, hR₀, fun p hp R hR => ⟨?_, ?_⟩⟩
    · obtain ⟨x, _, hx⟩ := exists_truncProfile_eq f K p (hR₀.trans hR)
      exact ⟨x, hx.symm⟩
    · rintro _ ⟨x, rfl⟩
      by_cases hx : |x| ≤ R
      · exact le_truncProfile f K p hx
      · exact (h p hp x (hR.trans_lt (not_le.mp hx))).trans
          (le_truncProfile f K p (by simpa using hR₀.trans hR))
  let H : ℝ × Ioi (0 : ℝ) → ℝ := fun p => sSup (range (profileObjective f K p))
  have hcont : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    obtain ⟨Q, hQ, hpQ⟩ := exists_compact_mem_nhds p
    obtain ⟨R₀, _, h⟩ := hloc Q hQ
    refine (truncProfile f R₀ K).continuous.continuousAt.congr ?_
    filter_upwards [hpQ] with q hq
    exact (h q hq R₀ le_rfl).csSup_eq.symm
  refine ⟨⟨H, hcont⟩, fun p => ?_, ?_⟩
  · obtain ⟨R₀, _, h⟩ := hloc {p} isCompact_singleton
    have hg := h p rfl R₀ le_rfl
    change IsGreatest _ (sSup _)
    rwa [hg.csSup_eq]
  · rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro Q hQ
    obtain ⟨R₀, _, h⟩ := hloc Q hQ
    obtain ⟨N, hN⟩ := exists_nat_ge R₀
    intro u hu
    filter_upwards [eventually_ge_atTop N] with R hR p hp
    have he : H p = truncProfile f R K p :=
      (h p hp R (hN.trans (by exact_mod_cast hR))).csSup_eq
    change (H p, truncProfile f R K p) ∈ u
    rw [he]
    exact refl_mem_uniformity hu

end FPPFluctuations.Landscape.InitialProfiles

end
