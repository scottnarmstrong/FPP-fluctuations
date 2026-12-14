module

public import FPPFluctuations.Landscape.Main.Rank.Contact.Contact
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import FPPFluctuations.Landscape.Main.Rank.Decay.GaussianDecay
import FPPFluctuations.Landscape.Main.Rank.Uniform.CompactSequence
import FPPFluctuations.Landscape.Main.Rank.Uniform.ContactDecay
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform approximation of the derivative ratio on changing grids (ls:499). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_uniform_fill_of_mesh {J : ℕ → Finset ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hfill : ∀ (n : ℕ) y, y ∈ Icc (-(n : ℝ)) (n : ℝ) → ∃ j ∈ J n, |j - y| < r n) :
    rankGridsFill J := by
  intro R ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R,
    hr.eventually (gt_mem_nhds hε)] with n hn hm y hy
  obtain ⟨j, hj, hjy⟩ := hfill n y ⟨(neg_le_neg hn).trans hy.1, hy.2.trans hn⟩
  exact ⟨j, hj, hjy.trans hm⟩

private theorem rank_uniform_eventually_error {Q V : ℕ → ℝ} {v ε : ℝ}
    (hQ : Tendsto Q atTop (𝓝 v)) (hV : Tendsto V atTop (𝓝 v)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |Q n - V n| < ε := by
  have hd := (hQ.sub hV).abs
  rw [sub_self, abs_zero] at hd
  exact hd.eventually (gt_mem_nhds hε)

private theorem rank_uniform_grid_tendsto_zero (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c)
    {g : ℕ → C(ℝ, ℝ)} (hu : ∀ n y, g n y ≤ M - c * y ^ 2)
    {J : ℕ → Finset ℝ} (x : ∀ n, J n)
    (hx : Tendsto (fun n => |(x n : ℝ)|) atTop atTop) :
    Tendsto (fun n => rankGridRatioProduct lam nu alpha (J n) (g n) (x n)) atTop (𝓝 0) := by
  obtain ⟨C, d, _, hd, hdecay⟩ := rank_gridDerivativeRatio_decay lam nu alpha hal han M c hc
  have hb (n : ℕ) :
      0 ≤ rankGridRatioProduct lam nu alpha (J n) (g n) (x n) ∧
      rankGridRatioProduct lam nu alpha (J n) (g n) (x n) ≤
        C * Real.exp (C * |(x n : ℝ)| - d * (x n : ℝ) ^ 2) :=
    hdecay (J n) (fun j => g n j) (x n) (fun j => hu n j)
  exact tendsto_const_nhds.squeeze (rank_uniform_tendsto_gaussian hx C d hd)
    (fun n => (hb n).1) (fun n => (hb n).2)

private theorem rank_uniform_contact_tendsto_zero (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c)
    {h : ℕ → C(ℝ, ℝ)} (hu : ∀ n y, h n y ≤ M - c * y ^ 2)
    {a : ℕ → ℝ} (ha : Tendsto (fun n => |a n|) atTop atTop) :
    Tendsto (fun n => rankContactRatioProduct lam nu alpha hal han M c hc (h n) (hu n) (a n))
      atTop (𝓝 0) := by
  obtain ⟨C, d, _, hd, hdecay⟩ := rank_contactRatio_product_decay lam nu alpha hal han M c hc
  have hb (n : ℕ) := hdecay (h n) (hu n) (a n)
  exact tendsto_const_nhds.squeeze (rank_uniform_tendsto_gaussian ha C d hd)
    (fun n => (hb n).1) (fun n => (hb n).2)

theorem rank_gridDerivativeRatio_uniform (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (A : Set.Ici (1 : ℝ)) (γ m : ℝ) (hγ : 0 < γ) :
    ∀ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass (A : ℝ) γ m)
        (a : ℝ) (g : C(ℝ, ℝ)) (J : Finset ℝ) (x : J),
        (∀ y, |g y - h y| ≤ r₀) → |(x : ℝ) - a| ≤ r₀ →
        (∀ y ∈ Icc (-R) R, ∃ j ∈ J, |j - y| < δ) →
        let q := Real.exp ((x : ℝ) * (lam.1 ^ 2 - nu.1 ^ 2)) *
          (rankGridSide .left lam x J (fun j => g j) (g x) /
            rankGridSide .left alpha x J (fun j => g j) (g x)) *
          (rankGridSide .right nu x J (fun j => g j) (g x) /
            rankGridSide .right alpha x J (fun j => g j) (g x))
        let c : ℝ := 1 / (A : ℝ)
        let hc : 0 < c := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one A.property)
        let hu : ∀ y, h y ≤ (A : ℝ) - c * y ^ 2 := by
          intro y
          change h y ≤ (A : ℝ) - (1 / (A : ℝ)) * y ^ 2
          rw [one_div, mul_comm, ← div_eq_mul_inv]
          exact hh.1 y
        let v := Real.exp (a * (lam.1 ^ 2 - nu.1 ^ 2)) *
          rankContactRatio .left alpha lam hal A c hc h hu a *
          rankContactRatio .right alpha nu han A c hc h hu a
        |q - v| ≤ ε := by
  intro ε hε
  let c : ℝ := 1 / (A : ℝ)
  have hc : 0 < c := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one A.property)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hrle (n : ℕ) : r n ≤ 1 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (div_le_iff₀ (by linarith only [hn])).2 (by linarith only [hn])
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra hn
  have hex (n : ℕ) :
      ∃ (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass (A : ℝ) γ m)
        (a : ℝ) (g : C(ℝ, ℝ)) (J : Finset ℝ) (x : J),
        (∀ y, |g y - h y| ≤ r n) ∧ |(x : ℝ) - a| ≤ r n ∧
        (∀ y ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ∃ j ∈ J, |j - y| < r n) ∧
        ε < |rankGridRatioProduct lam nu alpha J g x -
          rankContactRatioProduct lam nu alpha hal han A c hc h (rank_uniform_barrier_upper hh) a| := by
    by_contra! hgood
    exact hn ⟨r n, hrpos n, (n : ℝ) + 1, by positivity, r n, hrpos n, hgood⟩
  choose h hh a g J x hclose hx hmesh hbad using hex
  have hfill : rankGridsFill J := rank_uniform_fill_of_mesh hr fun n y hy =>
    hmesh n y ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have hu (n : ℕ) : ∀ y, h n y ≤ (A : ℝ) - c * y ^ 2 :=
    rank_uniform_barrier_upper (hh n)
  have hgu (n : ℕ) (y : ℝ) : g n y ≤ (A : ℝ) + 1 - c * y ^ 2 := by
    have hdiff := (le_abs_self (g n y - h n y)).trans ((hclose n y).trans (hrle n))
    linarith only [hu n y, hdiff]
  let Q (n : ℕ) := rankGridRatioProduct lam nu alpha (J n) (g n) (x n)
  let V (n : ℕ) := rankContactRatioProduct lam nu alpha hal han A c hc (h n) (hu n) (a n)
  rcases rank_uniform_anchor_subsequence_or_escape a with ⟨b, φ, hφ, ha⟩ | ha
  · obtain ⟨H, hH, ψ, hψ, hHlim⟩ :=
      rank_uniform_profile_subsequence A γ m hγ (fun n => hh (φ n))
    let σ := φ ∘ ψ
    have hσ : Tendsto σ atTop atTop := (hφ.comp hψ).tendsto_atTop
    have hab : Tendsto (a ∘ σ) atTop (𝓝 b) := ha.comp hψ.tendsto_atTop
    have hrσ : Tendsto (r ∘ σ) atTop (𝓝 0) := hr.comp hσ
    have hxlim : Tendsto (fun n => (x (σ n) : ℝ)) atTop (𝓝 b) := by
      apply hab.congr_dist
      refine tendsto_const_nhds.squeeze hrσ (fun _ => dist_nonneg) (fun n => ?_)
      rw [Real.dist_eq, abs_sub_comm]
      exact hx (σ n)
    have hglim : Tendsto (g ∘ σ) atTop (𝓝 H) :=
      rank_uniform_tendsto_perturbed (h := h ∘ σ) hHlim hrσ (fun n => hclose (σ n))
    have hfillσ : rankGridsFill (J ∘ σ) :=
      fun R η hη => hσ.eventually (hfill R η hη)
    have hHu : ∀ y, H y ≤ (A : ℝ) - c * y ^ 2 := rank_uniform_barrier_upper hH
    have hHu' : ∀ y, H y ≤ (A : ℝ) + 1 - c * y ^ 2 := by
      intro y
      linarith only [hHu y]
    let v := rankContactRatioProduct lam nu alpha hal han A c hc H hHu b
    have hQ : Tendsto (Q ∘ σ) atTop (𝓝 v) := by
      have hconv := rank_tendsto_gridRatioProduct lam nu alpha hal han ((A : ℝ) + 1) c hc
        hfillσ hglim (fun n => hgu (σ n)) hHu' hxlim
      rw [rank_contactRatioProduct_eq_of_envelope lam nu alpha hal han H b
        ((A : ℝ) + 1) c hc hHu' A c hc hHu] at hconv
      exact hconv
    have hV : Tendsto (V ∘ σ) atTop (𝓝 v) :=
      rank_tendsto_contactRatioProduct lam nu alpha hal han A c hc (g := h ∘ σ)
        hHlim (fun n => hu (σ n)) hHu hab
    obtain ⟨n, hn'⟩ := (rank_uniform_eventually_error hQ hV hε).exists
    exact (hbad (σ n)).not_gt hn'
  · have hxabs : Tendsto (fun n => |(x n : ℝ)|) atTop atTop :=
      rank_uniform_tendsto_abs_site ha fun n => (hx n).trans (hrle n)
    have hQ : Tendsto Q atTop (𝓝 0) :=
      rank_uniform_grid_tendsto_zero lam nu alpha hal han ((A : ℝ) + 1) c hc hgu x hxabs
    have hV : Tendsto V atTop (𝓝 0) :=
      rank_uniform_contact_tendsto_zero lam nu alpha hal han A c hc hu ha
    obtain ⟨n, hn'⟩ := (rank_uniform_eventually_error hQ hV hε).exists
    exact (hbad n).not_gt hn'

end FPPFluctuations.Landscape.Rank
