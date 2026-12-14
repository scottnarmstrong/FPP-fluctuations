module

public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeCurvature
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Curvature.Profile.Defs.Basic
import FPPFluctuations.Curvature.Profile.Compact.Finw08
import FPPFluctuations.Frozen.Curvature.ContDiffTwoSlopeCostOfUseful
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! The uniform quadratic Taylor remainder of the dual shape on the slope chart
(landscape.tex, ls:775–779 and ls:1074–1077). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem taylor_dual_second {f k v ψ : ℝ → ℝ} {a b c : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (k x) x)
    (hk : ∀ x ∈ Icc a b, c ≤ k x) (hc : 0 < c)
    (hv : ∀ q ∈ Ioo (f a) (f b), v q ∈ Ioo a b ∧ f (v q) = q)
    (hψ : ∀ q ∈ Ioo (f a) (f b), HasDerivAt ψ (-v q) q)
    {q : ℝ} (hq : q ∈ Ioo (f a) (f b)) :
    HasDerivAt (deriv ψ) (-(k (v q))⁻¹) q := by
  have hn : Ioo (f a) (f b) ∈ 𝓝 q := isOpen_Ioo.mem_nhds hq
  have heq : deriv ψ =ᶠ[𝓝 q] fun x => -v x :=
    Filter.mem_of_superset hn fun x hx => (hψ x hx).deriv
  exact (km4_taylor_inverse_hasDerivAt hd hk hc hv hq).neg.congr_of_eventuallyEq heq

private theorem taylor_dual_lagrange {f k v ψ : ℝ → ℝ} {a b c p q : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (k x) x) (hkc : Continuous k)
    (hk : ∀ x ∈ Icc a b, c ≤ k x) (hc : 0 < c)
    (hv : ∀ q ∈ Ioo (f a) (f b), v q ∈ Ioo a b ∧ f (v q) = q)
    (hψ : ∀ q ∈ Ioo (f a) (f b), HasDerivAt ψ (-v q) q)
    (hp : p ∈ Ioo (f a) (f b)) (hq : q ∈ Ioo (f a) (f b)) (hpq : p ≠ q) :
    ∃ ξ ∈ uIcc p q, ψ q - ψ p + v p * (q - p) = -(k (v ξ))⁻¹ * (q - p) ^ 2 / 2 := by
  let J := Ioo (f a) (f b)
  have hdiff : DifferentiableOn ℝ ψ J := fun x hx => (hψ x hx).differentiableAt.differentiableWithinAt
  have hsecond {x : ℝ} (hx : x ∈ J) := taylor_dual_second hd hk hc hv hψ hx
  have hdiff' : DifferentiableOn ℝ (deriv ψ) J :=
    fun x hx => (hsecond hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (deriv (deriv ψ)) J := by
    intro x hx
    have hvc := (km4_taylor_inverse_hasDerivAt hd hk hc hv hx).continuousAt
    have hpos := hc.trans_le (hk (v x) (Ioo_subset_Icc_self (hv x hx).1))
    have hlocal : ContinuousAt (fun y => -(k (v y))⁻¹) x :=
      (((hkc.continuousAt.comp hvc).inv₀ hpos.ne')).neg
    exact hlocal.continuousWithinAt.congr (fun y hy => (hsecond hy).deriv) (hsecond hx).deriv
  have hC2 : ContDiffOn ℝ 2 ψ J := by
    change ContDiffOn ℝ (1 + 1) ψ J
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2 ⟨hdiff, by simp, ?_⟩
    change ContDiffOn ℝ (0 + 1) (deriv ψ) J
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨hdiff', by simp, contDiffOn_zero.mpr hcont⟩
  have hsub : uIcc p q ⊆ J := (convex_Ioo _ _).ordConnected.uIcc_subset hp hq
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hpq (hC2.mono hsub)
  have hpoly : taylorWithinEval ψ 1 (uIcc p q) p q = ψ p - v p * (q - p) := by
    have hfirst := (hψ p hp).hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hpq p left_mem_uIcc)
    rw [taylorWithinEval_succ _ 0 _ _ _, taylor_within_zero_eval]
    simp only [smul_eq_mul]
    rw [iteratedDerivWithin_one, hfirst]
    ring
  have hξ' := uIoo_subset_uIcc_self hξ
  rw [hpoly, iteratedDeriv_succ, iteratedDeriv_one, (hsecond (hsub hξ')).deriv] at hTaylor
  norm_num [Nat.factorial] at hTaylor
  exact ⟨ξ, hξ', by linarith only [hTaylor]⟩

private theorem taylor_dual_uniform {f k v ψ : ℝ → ℝ} {a b c h : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (k x) x) (hkc : Continuous k)
    (hk : ∀ x ∈ Icc a b, c ≤ k x) (hc : 0 < c) (hh : 0 < h)
    (hv : ∀ q ∈ Ioo (f a) (f b), v q ∈ Ioo a b ∧ f (v q) = q)
    (hψ : ∀ q ∈ Ioo (f a) (f b), HasDerivAt ψ (-v q) q)
    (hchart : ∀ (θ : Slope) (q : ℝ), |q - f θ| < h → q ∈ Ioo (f a) (f b)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (θ : Slope) (q : ℝ), |q - f θ| ≤ δ →
        |ψ q - ψ (f θ) + v (f θ) * (q - f θ) +
          (q - f θ) ^ 2 / (2 * k (v (f θ)))| ≤ ε * (q - f θ) ^ 2 := by
  intro ε hε
  have hkInv : ContinuousOn (fun x => (k x)⁻¹) (Icc a b) :=
    hkc.continuousOn.inv₀ fun x hx => (hc.trans_le (hk x hx)).ne'
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hkInv) ε hε
  refine ⟨min (h / 2) (c * r / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro θ q hq
  let p := f θ
  have hpJ := hchart θ p (by simpa only [p, sub_self, abs_zero] using hh)
  have hqJ := hchart θ q (hq.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hh])))
  change |ψ q - ψ p + v p * (q - p) + (q - p) ^ 2 / (2 * k (v p))| ≤ ε * (q - p) ^ 2
  by_cases hpq : p = q
  · rw [← hpq]
    simp only [sub_self, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
      abs_zero, le_refl]
  obtain ⟨ξ, hξ, heq⟩ := taylor_dual_lagrange hd hkc hk hc hv hψ hpJ hqJ hpq
  have hξJ := (convex_Ioo _ _).ordConnected.uIcc_subset hpJ hqJ hξ
  obtain ⟨hvξ, hfvξ⟩ := hv ξ hξJ
  obtain ⟨hvp, hfvp⟩ := hv p hpJ
  have hdist : dist (v ξ) (v p) < r := by
    rw [Real.dist_eq]
    refine (km4_taylor_chart_abs_sub_le hd hk hc (Ioo_subset_Icc_self hvξ)
      (Ioo_subset_Icc_self hvp)).trans_lt ?_
    rw [hfvξ, hfvp, div_lt_iff₀ hc]
    have hle : |ξ - p| ≤ |q - p| := by
      simpa only [Real.dist_eq, abs_sub_comm p] using Real.dist_left_le_of_mem_uIcc hξ
    exact (hle.trans (hq.trans (min_le_right _ _))).trans_lt (by nlinarith only [mul_pos hc hr])
  have hclose : |(k (v p))⁻¹ - (k (v ξ))⁻¹| < ε := by
    rw [abs_sub_comm]
    simpa only [Real.dist_eq] using
      (hmod (v ξ) (Ioo_subset_Icc_self hvξ) (v p) (Ioo_subset_Icc_self hvp) hdist)
  rw [heq, show -(k (v ξ))⁻¹ * (q - p) ^ 2 / 2 + (q - p) ^ 2 / (2 * k (v p)) =
    ((k (v p))⁻¹ - (k (v ξ))⁻¹) * ((q - p) ^ 2 / 2) by
      rw [div_mul_eq_div_div, div_eq_mul_inv ((q - p) ^ 2 / 2) (k (v p))]
      ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q - p) ^ 2 / 2)]
  exact mul_le_mul hclose.le (by nlinarith only [sq_nonneg (q - p)]) (by positivity) hε.le

private theorem taylor_chart_enlarge {k : ℝ → ℝ} (hkc : Continuous k)
    {c : ℝ} (hc : 0 < c) (hk : ∀ t : ℝ, |t| ≤ 1 → c ≤ k t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∀ t ∈ Icc (-(1 + r)) (1 + r), c / 2 ≤ k t := by
  obtain ⟨ρ, hρ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-(5 : ℝ) / 4) (5 / 4))
      hkc.continuousOn) (c / 2) (by positivity)
  let r := min (ρ / 2) (1 / 4)
  have hr₀ : 0 < r := lt_min (by positivity) (by norm_num)
  have hr : r ≤ 1 / 4 := min_le_right _ _
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith only [hρ])
  refine ⟨r, hr₀, hr, ?_⟩
  intro t ht
  have ht' : t ∈ Icc (-(5 : ℝ) / 4) (5 / 4) :=
    ⟨by linarith only [ht.1, hr], by linarith only [ht.2, hr]⟩
  let u := max (-1) (min t 1)
  have hu : u ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hu' : u ∈ Icc (-(5 : ℝ) / 4) (5 / 4) :=
    ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have htu : dist t u < ρ := by
    rw [Real.dist_eq]
    refine (abs_le.mpr ⟨?_, ?_⟩).trans_lt hrρ
    · have h₁ : -1 ≤ t + r := by linarith only [ht.1]
      have h₂ : min t 1 ≤ t + r :=
        (min_le_left _ _).trans (le_add_of_nonneg_right hr₀.le)
      have := max_le h₁ h₂
      change u ≤ t + r at this
      linarith only [this]
    · have h₁ : t - r ≤ 1 := by linarith only [ht.2]
      have h₂ : t - r ≤ t := sub_le_self _ hr₀.le
      have : t - r ≤ u := (le_min h₂ h₁).trans (le_max_right _ _)
      linarith only [this]
  have hdiff := (abs_lt.mp (by simpa only [Real.dist_eq] using hmod t ht' u hu' htu)).1
  linarith only [hdiff, hk u (abs_le.mpr hu)]

private theorem taylor_slope_from_curvature
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    {c : ℝ} (hc : 0 < c) (hk : ∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost g.1) t) :
    (∃ h : ℝ, 0 < h ∧ ∀ (θ : Slope) (q : ℝ), |q - slopeTilt g θ| < h →
      ∃! v : Set.Ioo (-(5 : ℝ) / 4) (5 / 4), deriv (slopeCost g.1) v = q) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (θ : Slope) (q : ℝ), |q - slopeTilt g θ| ≤ δ →
        |dualSlopeCost g.1 q - slopeCost g.1 θ + q * θ +
          (q - slopeTilt g θ) ^ 2 / (2 * slopeCurvature g θ)| ≤
            ε * (q - slopeTilt g θ) ^ 2 := by
  let f := deriv (slopeCost g.1)
  let k := iteratedDeriv 2 (slopeCost g.1)
  have hd (x : ℝ) : HasDerivAt f (k x) x := by
    simp only [k, iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    exact (g.2.differentiable_deriv_two x).hasDerivAt
  have hkc : Continuous k := g.2.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨r, hr, hr₁, hkr⟩ := taylor_chart_enlarge hkc hc hk
  let a := -(1 + r)
  let b := 1 + r
  let J := Ioo (f a) (f b)
  have hab : a ≤ b := by dsimp [a, b]; linarith only [hr]
  have hc' : 0 < c / 2 := by positivity
  obtain ⟨κ, hκ, hmargin⟩ := abs_deriv_slopeCost_add_lt_of_useful F hU P hP g.1 hg
  let h := c / 2 * r
  have hh : 0 < h := mul_pos hc' hr
  have hchart (θ : Slope) (q : ℝ) (hq : |q - f θ| < h) : q ∈ J := by
    have ht : (-1 : ℝ) ≤ θ ∧ (θ : ℝ) ≤ 1 := θ.property
    exact km4_taylor_mem_tilt_interval hd hkr hc'
      ⟨by dsimp [a]; linarith only [ht.1, hr], by dsimp [b]; linarith only [ht.2, hr]⟩
      (by dsimp [a]; linarith only [ht.1]) (by dsimp [b]; linarith only [ht.2])
      hq
  have hsol (q : ℝ) (hq : q ∈ J) :=
    km4_taylor_existsUnique_slope hab hd hkr hc' hq
  have hJ (q : ℝ) (hq : q ∈ J) : |q| < g.1.1 (pt2 0 1) := by
    obtain ⟨t, ht, _⟩ := hsol q hq
    have htab : (t : ℝ) ∈ Ioo a b := t.property
    have htv : |(t : ℝ)| ≤ 5 / 4 := abs_le.mpr
      ⟨by dsimp [a] at htab; linarith only [htab.1, hr₁],
       by dsimp [b] at htab; linarith only [htab.2, hr₁]⟩
    rw [← ht]
    simpa only [add_zero] using hmargin t htv 0 (by simpa only [abs_zero] using hκ.le)
  have hdual (q : ℝ) (hq : q ∈ J) :=
    dualSlopeCost_hasDerivAt_of_useful F hU P hP g.1 hg q (hJ q hq)
  let v (q : ℝ) := -deriv (dualSlopeCost g.1) q
  have hdata (q : ℝ) (hq : q ∈ J) :
      v q ∈ Ioo a b ∧ f (v q) = q ∧
      dualSlopeCost g.1 q = slopeCost g.1 (v q) - q * v q ∧
      HasDerivAt (dualSlopeCost g.1) (-v q) q := by
    obtain ⟨t, ht, _, heq, hdiff⟩ := hdual q hq
    obtain ⟨s, hs, _⟩ := hsol q hq
    have hv : v q = t := by simp only [v, hdiff.deriv, neg_neg]
    rw [hv]
    exact ⟨(ht s).mp hs ▸ s.property, (ht t).mpr rfl, heq, hdiff⟩
  constructor
  · refine ⟨h, hh, fun θ q hq => ?_⟩
    have hqJ := hchart θ q hq
    obtain ⟨t, ht, _, _, _⟩ := hdual q hqJ
    have ht' := (hdata q hqJ).1
    have htAB : v q ∈ Ioo (-(5 : ℝ) / 4) (5 / 4) :=
      ⟨by dsimp [a] at ht'; linarith only [ht'.1, hr₁],
       by dsimp [b] at ht'; linarith only [ht'.2, hr₁]⟩
    refine ⟨⟨v q, htAB⟩, (hdata q hqJ).2.1, fun s hs => Subtype.ext ?_⟩
    exact ((ht s).mp hs).trans ((ht (v q)).mp (hdata q hqJ).2.1).symm
  · intro ε hε
    obtain ⟨δ, hδ, hrem⟩ := taylor_dual_uniform hd hkc hkr hc' hh
      (fun q hq => ⟨(hdata q hq).1, (hdata q hq).2.1⟩)
      (fun q hq => (hdata q hq).2.2.2) hchart ε hε
    refine ⟨δ, hδ, fun θ q hq => ?_⟩
    have hp : f θ ∈ J := hchart θ (f θ) (by simpa only [sub_self, abs_zero] using hh)
    obtain ⟨t, ht, _, _, _⟩ := hdual (f θ) hp
    have heq : v (f θ) = θ :=
      ((ht (v (f θ))).mp (hdata (f θ) hp).2.1).trans ((ht θ).mp rfl).symm
    have hval := (hdata (f θ) hp).2.2.1
    have hbound := hrem θ q hq
    rw [hval, heq] at hbound
    have hlinear : dualSlopeCost g.1 q - (slopeCost g.1 θ - f θ * θ) + θ * (q - f θ) =
        dualSlopeCost g.1 q - slopeCost g.1 θ + q * θ := by ring
    rw [hlinear] at hbound
    exact hbound

/-- A common interior neighborhood of inverse tilts and the uniform quadratic remainder
for the dual cost (ls:775–779 and ls:1074–1077). -/
theorem km4_dual_taylor
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    (∃ h : ℝ, 0 < h ∧ ∀ (θ : Slope) (q : ℝ), |q - slopeTilt g θ| < h →
      ∃! v : Set.Ioo (-(5 : ℝ) / 4) (5 / 4), deriv (slopeCost g.1) v = q) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (θ : Slope) (q : ℝ), |q - slopeTilt g θ| ≤ δ →
        |dualSlopeCost g.1 q - slopeCost g.1 θ + q * θ +
          (q - slopeTilt g θ) ^ 2 / (2 * slopeCurvature g θ)| ≤
            ε * (q - slopeTilt g θ) ^ 2 := by
  obtain ⟨_, c, _, hc, _, hk, _⟩ :=
    contDiff_two_slopeCost_of_useful F _hU.exp_moment _hU.atom_zero _hU.atom_min P _hP g.1 _hg
  exact taylor_slope_from_curvature F P _hU _hP g _hg hc (fun t ht => (hk t ht).1)

end FPPFluctuations.Landscape.Lattice
