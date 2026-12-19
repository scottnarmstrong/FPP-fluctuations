module

public import FPPFluctuations.Landscape.InitialProfiles.Truncated
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Bounds for the objective and moduli of continuity of the truncated suprema, uniform over a
compact set of fields (landscape.tex line 1102, "continuity and the vanishing mesh"). -/

public section

open Set Filter
open scoped Topology Uniformity

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape

/-- Destinations with `|y| ≤ M` and time in `[δ, T]`. -/
@[expose] def profileBox (M δ T : ℝ) : Set (ℝ × Ioi (0 : ℝ)) :=
  {p | |p.1| ≤ M ∧ δ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T}

theorem isCompact_profileBox {δ : ℝ} (hδ : 0 < δ) (M T : ℝ) : IsCompact (profileBox M δ T) := by
  have h : IsCompact ((↑) ⁻¹' Icc δ T : Set (Ioi (0 : ℝ))) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
      (fun x hx => ⟨⟨x, hδ.trans_le hx.1⟩, rfl⟩)
  convert (isCompact_Icc (a := -M) (b := M)).prod h using 1
  ext p
  simp only [profileBox, mem_ofPred_eq, abs_le, mem_prod, mem_Icc, mem_preimage]

theorem exists_subset_profileBox {Q : Set (ℝ × Ioi (0 : ℝ))} (hQ : IsCompact Q) :
    ∃ M δ T : ℝ, 0 ≤ M ∧ 0 < δ ∧ δ ≤ T ∧ Q ⊆ profileBox M δ T := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 1, 1, le_rfl, one_pos, le_rfl, empty_subset _⟩
  have ht : Continuous fun p : ℝ × Ioi (0 : ℝ) => (p.2 : ℝ) := by fun_prop
  have hy : Continuous fun p : ℝ × Ioi (0 : ℝ) => |p.1| := by fun_prop
  obtain ⟨a, ha, hmin⟩ := hQ.exists_isMinOn hne ht.continuousOn
  obtain ⟨b, hb, hmax⟩ := hQ.exists_isMaxOn hne ht.continuousOn
  obtain ⟨d, hd, hyd⟩ := hQ.exists_isMaxOn hne hy.continuousOn
  exact ⟨|d.1|, a.2, b.2, abs_nonneg _, a.2.2, hmin hb,
    fun p hp => ⟨hyd hp, hmin hp, hmax hp⟩⟩

/-- A common lower bound for the start `0`. -/
theorem exists_objective_lower (f : C(ℝ, ℝ)) {𝒦 : Set Field} (h𝒦 : IsCompact 𝒦)
    {Q : Set (ℝ × Ioi (0 : ℝ))} (hQ : IsCompact Q) :
    ∃ L : ℝ, ∀ K ∈ 𝒦, ∀ p ∈ Q, L ≤ profileObjective f K p 0 := by
  have hc : Continuous fun a : Field × (ℝ × Ioi (0 : ℝ)) => profileObjective f a.1 a.2 0 :=
    (continuous_profileObjective f).comp (by fun_prop : Continuous fun a => (a, (0 : ℝ)))
  obtain ⟨L, hL⟩ := ((h𝒦.prod hQ).image hc).bddBelow
  exact ⟨L, fun K hK p hp => hL (mem_image_of_mem _ (mk_mem_prod hK hp))⟩

private theorem exists_common_modulus {X Y : Type*} [UniformSpace X] [PseudoMetricSpace Y]
    {φ : X × Y → ℝ} (hφ : Continuous φ) {A : Set X} (hA : IsCompact A) {B : Set Y}
    (hB : IsCompact B) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ A, ∀ y ∈ B, ∀ y' ∈ B, dist y y' < ρ →
      |φ (x, y) - φ (x, y')| < η := by
  have h := (hA.prod hB).uniformContinuousOn_of_continuous hφ.continuousOn
  have hU := h (Metric.dist_mem_uniformity hη)
  rw [mem_map, mem_inf_principal, uniformity_prod_eq_comap_prod, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := mem_prod_iff.mp hV
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_uniformity_dist.mp hV₂
  refine ⟨ρ, hρ, fun x hx y hy y' hy' hd => ?_⟩
  have hmem : ((x, y), (x, y')) ∈ {q : (X × Y) × (X × Y) |
      ((q.1.1, q.2.1), (q.1.2, q.2.2)) ∈ V} :=
    hVV ⟨refl_mem_uniformity hV₁, hρV hd⟩
  have := hVU hmem ⟨mk_mem_prod hx hy, mk_mem_prod hx hy'⟩
  simpa only [mem_preimage, mem_ofPred_eq, Real.dist_eq] using this

/-- A common modulus for the truncated suprema in the destination and for the objective in the
start. -/
theorem exists_profile_modulus (f : C(ℝ, ℝ)) {𝒦 : Set Field} (h𝒦 : IsCompact 𝒦)
    {Q : Set (ℝ × Ioi (0 : ℝ))} (hQ : IsCompact Q) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ K ∈ 𝒦,
      (∀ p ∈ Q, ∀ q ∈ Q, |p.1 - q.1| < ρ → |(p.2 : ℝ) - q.2| < ρ →
        |truncProfile f R K p - truncProfile f R K q| < η) ∧
      ∀ p ∈ Q, ∀ x x', |x| ≤ R → |x'| ≤ R → |x - x'| < ρ →
        |profileObjective f K p x - profileObjective f K p x'| < η := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_common_modulus
    (continuous_sSup_profileObjective f R) h𝒦 hQ hη
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_common_modulus (continuous_profileObjective f)
    (h𝒦.prod hQ) (isCompact_Icc (a := -R) (b := R)) hη
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun K hK => ⟨fun p hp q hq hy ht => ?_,
    fun p hp x x' hx hx' hd => ?_⟩⟩
  · refine h₁ K hK p hp q hq (max_lt ?_ ?_)
    · exact hy.trans_le (min_le_left _ _)
    · exact ht.trans_le (min_le_left _ _)
  · exact h₂ (K, p) (mk_mem_prod hK hp) x (abs_le.mp hx) x' (abs_le.mp hx')
      (hd.trans_le (min_le_right _ _))

end FPPFluctuations.Landscape.InitialProfiles

end
