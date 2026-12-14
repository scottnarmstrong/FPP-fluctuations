module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
import FPPFluctuations.Landscape.Main.Rank.Compare.Passage
import FPPFluctuations.Landscape.Main.Rank.Contact.Contact

/-! Proposition 4.1 (ls:400–408). The product of left and right contact
coefficients has rank at most one, and the relative errors on the finite
parameter lists admit one modulus (ls:485–502). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_compare_pair_modulus (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (A : Set.Ici (1 : ℝ)) (γ m : ℝ) (hγ : 0 < γ) :
    ∃ ε : ℝ → ℝ, (∀ r, 0 ≤ ε r) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ r > 0, ∀ (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m)
        (x : ℝ) (g₀ g₁ : C(ℝ, ℝ)), (∀ y, g₀ y ≤ g₁ y) →
        (∀ y, r < |y - x| → g₀ y = g₁ y) →
        (∀ y, |g₀ y - h y| ≤ r) → (∀ y, |g₁ y - h y| ≤ r) →
        let v := rankContactRatioProduct lam nu alpha hal han A (1 / (A : ℝ))
          (one_div_pos.mpr (zero_lt_one.trans_le A.property)) h (rank_compare_barrier_upper hh) x
        |rankCompareIncrement lam nu g₀ g₁ - v * rankCompareIncrement alpha alpha g₀ g₁| ≤
          ε r * rankCompareIncrement alpha alpha g₀ g₁ := by
  let c : ℝ := 1 / (A : ℝ)
  have hc : 0 < c := one_div_pos.mpr (zero_lt_one.trans_le A.property)
  let v (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m) (x : ℝ) :=
    rankContactRatioProduct lam nu alpha hal han A c hc h (rank_compare_barrier_upper hh) x
  let err (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m) (x : ℝ) (g₀ g₁ : C(ℝ, ℝ)) :=
    |rankCompareIncrement lam nu g₀ g₁ - v h hh x * rankCompareIncrement alpha alpha g₀ g₁|
  let S (r : ℝ) : Set ℝ := insert 0 { e |
    ∃ (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m) (x : ℝ) (g₀ g₁ : C(ℝ, ℝ)),
      (∀ y, g₀ y ≤ g₁ y) ∧ (∀ y, r < |y - x| → g₀ y = g₁ y) ∧
      (∀ y, |g₀ y - h y| ≤ r) ∧ (∀ y, |g₁ y - h y| ≤ r) ∧
      0 < rankCompareIncrement alpha alpha g₀ g₁ ∧
      e = err h hh x g₀ g₁ / rankCompareIncrement alpha alpha g₀ g₁ }
  have hz (r : ℝ) : 0 ∈ S r := mem_insert _ _
  have hbdd (r : ℝ) : BddAbove (S r) := by
    obtain ⟨E, hE, hbound⟩ := rank_compare_error_bounded lam nu alpha hal han A γ m r
    refine ⟨E, ?_⟩
    rintro e (rfl | ⟨h, hh, x, g₀, g₁, hle, _, hc₀, hc₁, hd, rfl⟩)
    · exact hE
    · exact (div_le_iff₀ hd).mpr (hbound h hh x g₀ g₁ hle hc₀ hc₁)
  have hnon (r : ℝ) : 0 ≤ sSup (S r) := le_csSup (hbdd r) (hz r)
  refine ⟨fun r => sSup (S r), hnon, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨r₀, hr₀, hs⟩ := rank_compare_error_small lam nu alpha hal han A γ m hγ (η / 2)
      (half_pos hη)
    have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r₀ :=
      (gt_mem_nhds hr₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear] with r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnon r)]
    refine (csSup_le ⟨0, hz r⟩ ?_).trans_lt (half_lt_self hη)
    rintro e (rfl | ⟨h, hh, x, g₀, g₁, hle, hloc, hc₀, hc₁, hd, rfl⟩)
    · exact (half_pos hη).le
    · exact (div_le_iff₀ hd).mpr (hs r hr.le h hh x g₀ g₁ hle hloc hc₀ hc₁)
  · intro r _ h hh x g₀ g₁ hle hloc hc₀ hc₁
    have hu (y : ℝ) : g₁ y ≤ A + r - c * y ^ 2 := by
      have hh' : h y ≤ A - c * y ^ 2 := rank_compare_barrier_upper hh y
      linarith only [hh', (le_abs_self (g₁ y - h y)).trans (hc₁ y)]
    rcases (rank_compare_profile_increment_nonneg alpha alpha hle (A + r) c hc hu).eq_or_lt with
      hz' | hd
    · obtain ⟨E, _, hE⟩ := rank_compare_error_bounded lam nu alpha hal han A γ m r
      have hzero : err h hh x g₀ g₁ ≤ E * rankCompareIncrement alpha alpha g₀ g₁ :=
        hE h hh x g₀ g₁ hle hc₀ hc₁
      change err h hh x g₀ g₁ ≤ _ * rankCompareIncrement alpha alpha g₀ g₁
      rw [← hz', mul_zero] at hzero ⊢
      exact hzero
    · exact (div_le_iff₀ hd).mp (le_csSup (hbdd r)
        (mem_insert_of_mem _ ⟨h, hh, x, g₀, g₁, hle, hloc, hc₀, hc₁, hd, rfl⟩))

/-- The proposition in ls:400–408, with the factors identified by ls:485–489. -/
theorem rank_shortInterval_comparison {p q : ℕ} (lam : Fin p → PositiveParameter)
    (nu : Fin q → PositiveParameter) (alpha : PositiveParameter)
    (hal : ∀ i, alpha.1 < (lam i).1) (han : ∀ j, alpha.1 < (nu j).1)
    (A γ m : ℝ) (hA : 1 ≤ A) (hγ : 0 < γ) (_hγ₁ : γ < 1) :
    ∃ (L : ℝ → C(ℝ, ℝ) → Fin p → ℝ) (R : ℝ → C(ℝ, ℝ) → Fin q → ℝ)
      (C : ℝ) (ε : ℝ → ℝ), 0 ≤ C ∧ (∀ r > 0, 0 ≤ ε r) ∧
      Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ (x : ℝ) (h : C(ℝ, ℝ)), h ∈ rankBarrierClass A γ m →
        (∀ i, Tendsto (fun b : ℝ =>
          rankProfileSide .left (lam i) x h (h x + b) /
            rankProfileSide .left alpha x h (h x + b)) (𝓝[>] 0)
          (𝓝 (Real.exp (-(x * (lam i).1 ^ 2)) * L x h i))) ∧
        (∀ j, Tendsto (fun b : ℝ =>
          rankProfileSide .right (nu j) x h (h x + b) /
            rankProfileSide .right alpha x h (h x + b)) (𝓝[>] 0)
          (𝓝 (Real.exp (x * (nu j).1 ^ 2) * R x h j))) ∧
        (∀ i j, |L x h i * R x h j| ≤ C) ∧
        ∀ r > 0, ∀ g₀ g₁ : C(ℝ, ℝ), (∀ y, g₀ y ≤ g₁ y) →
          (∀ y, r < |y - x| → g₀ y = g₁ y) →
          (∀ y, |g₀ y - h y| ≤ r) → (∀ y, |g₁ y - h y| ≤ r) →
          let Δ := fun a b => (rankProfileTest a b g₁).toReal - (rankProfileTest a b g₀).toReal
          0 ≤ Δ alpha alpha ∧ ∀ i j,
            |Δ (lam i) (nu j) - L x h i * R x h j * Δ alpha alpha| ≤
              ε r * Δ alpha alpha := by
  classical
  let A' : Ici (1 : ℝ) := ⟨A, hA⟩
  let c : ℝ := 1 / A
  have hc : 0 < c := one_div_pos.mpr (zero_lt_one.trans_le hA)
  let L (x : ℝ) (h : C(ℝ, ℝ)) (i : Fin p) :=
    if hh : h ∈ rankBarrierClass A γ m then
      Real.exp (x * (lam i).1 ^ 2) *
        rankContactRatio .left alpha (lam i) (hal i) A c hc h (rank_compare_barrier_upper hh) x
    else 0
  let R (x : ℝ) (h : C(ℝ, ℝ)) (j : Fin q) :=
    if hh : h ∈ rankBarrierClass A γ m then
      Real.exp (-(x * (nu j).1 ^ 2)) *
        rankContactRatio .right alpha (nu j) (han j) A c hc h (rank_compare_barrier_upper hh) x
    else 0
  choose B hB hbound using fun k : Fin p × Fin q =>
    rank_compare_contact_bounded (lam k.1) (nu k.2) alpha (hal k.1) (han k.2) A' γ m
  choose e he helim hecmp using fun k : Fin p × Fin q =>
    rank_compare_pair_modulus (lam k.1) (nu k.2) alpha (hal k.1) (han k.2) A' γ m hγ
  let C := ∑ k, B k
  let ε (r : ℝ) := ∑ k, e k r
  have hεlim : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => helim k)
  refine ⟨L, R, C, ε, Finset.sum_nonneg fun k _ => hB k,
    fun r _ => Finset.sum_nonneg fun k _ => he k r, hεlim, ?_⟩
  intro x h hh
  have hL (i) : Real.exp (-(x * (lam i).1 ^ 2)) * L x h i =
      rankContactRatio .left alpha (lam i) (hal i) A c hc h (rank_compare_barrier_upper hh) x := by
    dsimp only [L]
    rw [dite_eq_left hh, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hR (j) : Real.exp (x * (nu j).1 ^ 2) * R x h j =
      rankContactRatio .right alpha (nu j) (han j) A c hc h (rank_compare_barrier_upper hh) x := by
    dsimp only [R]
    rw [dite_eq_left hh, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hprod (i j) : L x h i * R x h j =
      rankContactRatioProduct (lam i) (nu j) alpha (hal i) (han j) A c hc h
        (rank_compare_barrier_upper hh) x := by
    simp only [L, R, dite_eq_left hh, rankContactRatioProduct]
    rw [show x * ((lam i).1 ^ 2 - (nu j).1 ^ 2) =
      x * (lam i).1 ^ 2 + -(x * (nu j).1 ^ 2) by ring, Real.exp_add]
    ring
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, ?_⟩
  · rw [hL]
    exact (rank_contactRatio_spec .left alpha (lam i) (hal i) A c hc h
      (rank_compare_barrier_upper hh) x).1
  · rw [hR]
    exact (rank_contactRatio_spec .right alpha (nu j) (han j) A c hc h
      (rank_compare_barrier_upper hh) x).1
  · rw [hprod]
    exact (hbound (i, j) h hh x).trans
      (Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ (i, j)))
  · intro r hr g₀ g₁ hle hloc hc₀ hc₁
    have hu (y : ℝ) : g₁ y ≤ A + r - c * y ^ 2 := by
      have hh' : h y ≤ A - c * y ^ 2 := rank_compare_barrier_upper hh y
      linarith only [hh', (le_abs_self (g₁ y - h y)).trans (hc₁ y)]
    have hd := rank_compare_profile_increment_nonneg alpha alpha hle (A + r) c hc hu
    refine ⟨hd, fun i j => ?_⟩
    rw [hprod]
    exact (hecmp (i, j) r hr h hh x g₀ g₁ hle hloc hc₀ hc₁).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => he k r) (Finset.mem_univ (i, j))) hd)

end FPPFluctuations.Landscape.Rank
