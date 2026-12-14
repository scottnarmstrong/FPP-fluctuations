module

public import FPPFluctuations.Landscape.Main.Rank.Contact.Contact
import FPPFluctuations.Landscape.Main.Rank.Contact.LiftLog
import FPPFluctuations.Landscape.Main.Rank.Contact.Moving
import FPPFluctuations.Landscape.Main.Rank.Decay.GaussianDecay
import Mathlib.Topology.Order.OrderClosed

/-! Products of contact ratios and their Gaussian bound (ls:485–497). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- The derivative ratio on a grid, evaluated at the actual height of the profile. -/
noncomputable def rankGridRatioProduct (lam nu alpha : PositiveParameter)
    (J : Finset ℝ) (g : C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  Real.exp (x * (lam.1 ^ 2 - nu.1 ^ 2)) *
    (rankGridSide .left lam x J (fun j => g j) (g x) /
      rankGridSide .left alpha x J (fun j => g j) (g x)) *
    (rankGridSide .right nu x J (fun j => g j) (g x) /
      rankGridSide .right alpha x J (fun j => g j) (g x))

/-- The coefficient in the continuous-barrier derivative comparison. -/
noncomputable def rankContactRatioProduct (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (M c : ℝ) (hc : 0 < c) (h : C(ℝ, ℝ)) (hu : ∀ y, h y ≤ M - c * y ^ 2)
    (x : ℝ) : ℝ :=
  Real.exp (x * (lam.1 ^ 2 - nu.1 ^ 2)) *
    rankContactRatio .left alpha lam hal M c hc h hu x *
    rankContactRatio .right alpha nu han M c hc h hu x

theorem rank_contactRatioProduct_eq_of_envelope (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1) (h : C(ℝ, ℝ)) (x : ℝ)
    (M c : ℝ) (hc : 0 < c) (hu : ∀ y, h y ≤ M - c * y ^ 2)
    (M' c' : ℝ) (hc' : 0 < c') (hu' : ∀ y, h y ≤ M' - c' * y ^ 2) :
    rankContactRatioProduct lam nu alpha hal han M c hc h hu x =
      rankContactRatioProduct lam nu alpha hal han M' c' hc' h hu' x := by
  unfold rankContactRatioProduct
  rw [rank_contactRatio_eq_of_envelope .left alpha lam hal h x M c hc hu M' c' hc' hu',
    rank_contactRatio_eq_of_envelope .right alpha nu han h x M c hc hu M' c' hc' hu']

private theorem rank_uniform_tendsto_exp_factor (lam nu : PositiveParameter)
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => Real.exp (x n * (lam.1 ^ 2 - nu.1 ^ 2))) atTop
      (𝓝 (Real.exp (a * (lam.1 ^ 2 - nu.1 ^ 2)))) :=
  Real.continuous_exp.continuousAt.tendsto.comp (hx.mul_const _)

theorem rank_tendsto_gridRatioProduct (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (M c : ℝ) (hc : 0 < c) {J : ℕ → Finset ℝ} (hJ : rankGridsFill J)
    {g : ℕ → C(ℝ, ℝ)} {h : C(ℝ, ℝ)} (hg : Tendsto g atTop (𝓝 h))
    (hupper : ∀ n y, g n y ≤ M - c * y ^ 2) (hu : ∀ y, h y ≤ M - c * y ^ 2)
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => rankGridRatioProduct lam nu alpha (J n) (g n) (x n)) atTop
      (𝓝 (rankContactRatioProduct lam nu alpha hal han M c hc h hu a)) := by
  have hL := rank_tendsto_gridSide_ratio_at_contact .left alpha lam hal M c hc J hJ
    g h hg hupper x a hx _ (rank_contactRatio_spec .left alpha lam hal M c hc h hu a).1
  have hR := rank_tendsto_gridSide_ratio_at_contact .right alpha nu han M c hc J hJ
    g h hg hupper x a hx _ (rank_contactRatio_spec .right alpha nu han M c hc h hu a).1
  exact ((rank_uniform_tendsto_exp_factor lam nu hx).mul hL).mul hR

theorem rank_tendsto_contactRatioProduct (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (M c : ℝ) (hc : 0 < c) {g : ℕ → C(ℝ, ℝ)} {h : C(ℝ, ℝ)}
    (hg : Tendsto g atTop (𝓝 h)) (hupper : ∀ n y, g n y ≤ M - c * y ^ 2)
    (hu : ∀ y, h y ≤ M - c * y ^ 2) {x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => rankContactRatioProduct lam nu alpha hal han M c hc (g n) (hupper n) (x n))
      atTop (𝓝 (rankContactRatioProduct lam nu alpha hal han M c hc h hu a)) := by
  have hL := rank_tendsto_contactRatio .left alpha lam hal M c hc g h hg hupper hu x a hx
  have hR := rank_tendsto_contactRatio .right alpha nu han M c hc g h hg hupper hu x a hx
  exact ((rank_uniform_tendsto_exp_factor lam nu hx).mul hL).mul hR

theorem rank_contactRatio_product_decay (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1) (M c : ℝ) (hc : 0 < c) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (h : C(ℝ, ℝ)) (hu : ∀ y, h y ≤ M - c * y ^ 2) (x : ℝ),
        let v := Real.exp (x * (lam.1 ^ 2 - nu.1 ^ 2)) *
          rankContactRatio .left alpha lam hal M c hc h hu x *
          rankContactRatio .right alpha nu han M c hc h hu x
        0 ≤ v ∧ v ≤ C * Real.exp (C * |x| - d * x ^ 2) := by
  classical
  obtain ⟨C, d, hC, hd, hdecay⟩ := rank_gridDerivativeRatio_decay lam nu alpha hal han M c hc
  refine ⟨C, d, hC, hd, fun h hu x => ?_⟩
  obtain ⟨J, _, hJ⟩ := rank_contact_exists_mono_filling
  let K (n : ℕ) := insert x (J n)
  have hK : rankGridsFill K := by
    intro R ε hε
    filter_upwards [hJ R ε hε] with n hn y hy
    obtain ⟨j, hj, hjy⟩ := hn y hy
    exact ⟨j, Finset.mem_insert_of_mem hj, hjy⟩
  have hlim := rank_tendsto_gridRatioProduct lam nu alpha hal han M c hc hK
    (g := fun _ => h) (x := fun _ => x) tendsto_const_nhds (fun _ => hu) hu tendsto_const_nhds
  have hb (n : ℕ) :
      0 ≤ rankGridRatioProduct lam nu alpha (K n) h x ∧
      rankGridRatioProduct lam nu alpha (K n) h x ≤ C * Real.exp (C * |x| - d * x ^ 2) :=
    hdecay (K n) (fun j => h j) ⟨x, Finset.mem_insert_self x (J n)⟩ (fun j => hu j)
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n => (hb n).1), le_of_tendsto hlim (.of_forall fun n => (hb n).2)⟩

end FPPFluctuations.Landscape.Rank
