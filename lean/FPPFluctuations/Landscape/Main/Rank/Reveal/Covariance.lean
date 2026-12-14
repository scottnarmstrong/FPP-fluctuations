module

public import FPPFluctuations.Landscape.Main.Rank.Product.TwoCopy
public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import FPPFluctuations.Landscape.Main.Rank.Compare.RankOne
import FPPFluctuations.Landscape.Main.Rank.Reveal.RevealError
import Mathlib.MeasureTheory.Integral.Prod

/-! The two-copy errors for the swapped covariances are charged to the reveal
decomposition of a single reference variance (ls:513–529). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem rank_reveal_covariance_budget {N : ℕ} (P : ProbabilityMeasure (Fin N → ℝ))
    (hP : iIndepFun (fun i w => w i) (P : Measure (Fin N → ℝ)))
    (U V W X Y : (Fin N → ℝ) → ℝ)
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) (hX : Measurable X)
    (hY : Measurable Y)
    {Bu Bv Bw Bx By : ℝ} (hbU : ∀ w, |U w| ≤ Bu) (hbV : ∀ w, |V w| ≤ Bv)
    (hbW : ∀ w, |W w| ≤ Bw) (hbX : ∀ w, |X w| ≤ Bx) (hbY : ∀ w, |Y w| ≤ By)
    {K : ℝ}
    (hpoint : let μ := (P : Measure (Fin N → ℝ))
      ∀ n w s t,
        |rankRevealIncrement μ U n w s t * rankRevealIncrement μ V n w s t -
          rankRevealIncrement μ W n w s t * rankRevealIncrement μ X n w s t| ≤
          K * (rankRevealIncrement μ Y n w s t) ^ 2) :
    |cov[U, V; (P : Measure (Fin N → ℝ))] - cov[W, X; (P : Measure (Fin N → ℝ))]| ≤
      K * cov[Y, Y; (P : Measure (Fin N → ℝ))] := by
  let μ := (P : Measure (Fin N → ℝ))
  let ρ (n : Fin N) := μ.map (fun w => w n)
  let (n : Fin N) : IsProbabilityMeasure (ρ n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).mpr inferInstance
  let η (n : Fin N) := μ.prod ((ρ n).prod (ρ n))
  let F (A B : (Fin N → ℝ) → ℝ) (n : Fin N) (v : (Fin N → ℝ) × (ℝ × ℝ)) :=
    rankRevealIncrement μ A n v.1 v.2.1 v.2.2 * rankRevealIncrement μ B n v.1 v.2.1 v.2.2
  have hint {A B : (Fin N → ℝ) → ℝ} (ha : Measurable A) (hb : Measurable B)
      {a b : ℝ} (hab : ∀ w, |A w| ≤ a) (hbb : ∀ w, |B w| ≤ b) (n : Fin N) :
      Integrable (F A B n) (η n) :=
    rank_integrable_of_bounded
      ((rank_reveal_increment_measurable μ ha n).mul (rank_reveal_increment_measurable μ hb n))
      (fun v => rank_abs_mul_le (rank_reveal_increment_bound μ hab n v.1 v.2.1 v.2.2)
        (rank_reveal_increment_bound μ hbb n v.1 v.2.1 v.2.2))
  have hcov {A B : (Fin N → ℝ) → ℝ} (ha : Measurable A) (hb : Measurable B)
      {a b : ℝ} (hab : ∀ w, |A w| ≤ a) (hbb : ∀ w, |B w| ≤ b) :
      cov[A, B; μ] = (1 / 2) * ∑ n : Fin N, ∫ v, F A B n v ∂(η n) := by
    have hc := rank_covariance_reveal_sum P hP A B ha hb
      ⟨max a b, fun w => ⟨(hab w).trans (le_max_left _ _), (hbb w).trans (le_max_right _ _)⟩⟩
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (integral_prod (F A B n) (hint ha hb hab hbb n)).symm
  have hpiece (n : Fin N) :
      |(∫ v, F U V n v ∂(η n)) - (∫ v, F W X n v ∂(η n))| ≤
        K * (∫ v, F Y Y n v ∂(η n)) := by
    have hi := (hint hU hV hbU hbV n).sub (hint hW hX hbW hbX n)
    rw [← integral_sub (hint hU hV hbU hbV n) (hint hW hX hbW hbX n),
      ← integral_const_mul K]
    exact abs_integral_le_integral_abs.trans (integral_mono hi.abs
      ((hint hY hY hbY hbY n).const_mul K) (fun v => by
        simpa only [F, pow_two] using hpoint n v.1 v.2.1 v.2.2))
  rw [hcov hU hV hbU hbV, hcov hW hX hbW hbX, hcov hY hY hbY hbY, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_left_comm K, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ n : Fin N, |(∫ v, F U V n v ∂(η n)) - (∫ v, F W X n v ∂(η n))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : Fin N, K * (∫ v, F Y Y n v ∂(η n)) :=
      Finset.sum_le_sum fun n _ => hpiece n
    _ = _ := (Finset.mul_sum ..).symm

/-- Variance-relative swapped covariance bound for a monotone, coordinate-local perturbation
of a deterministic profile (ls:513–529). -/
theorem rank_reveal_covariance {p q : ℕ} (lam : Fin p → PositiveParameter)
    (nu : Fin q → PositiveParameter) (alpha : PositiveParameter)
    (hal : ∀ i, alpha.1 < (lam i).1) (han : ∀ j, alpha.1 < (nu j).1)
    (A γ m : ℝ) (hA : 1 ≤ A) (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ (ε : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ (∀ r > 0, 0 ≤ ε r) ∧
      Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ (h : C(ℝ, ℝ)), h ∈ rankBarrierClass A γ m → ∀ r ∈ Ioo (0 : ℝ) r₀,
        ∀ (N : ℕ) (z : Fin N → ℝ) (P : ProbabilityMeasure (Fin N → ℝ))
          (G : (Fin N → ℝ) → C(ℝ, ℝ)),
          iIndepFun (fun i w => w i) (P : Measure (Fin N → ℝ)) → Measurable G →
          (∀ w w', w ≤ w' → ∀ y, G w y ≤ G w' y) →
          (∀ w y, |G w y - h y| ≤ r) →
          (∀ n w w', (∀ i, i ≠ n → w i = w' i) →
            ∀ y, r < |y - z n| → G w y = G w' y) →
          let Z := fun a b w => (rankProfileTest a b (G w)).toReal
          ∀ i j k l,
            |cov[Z (lam i) (nu j), Z (lam k) (nu l); (P : Measure (Fin N → ℝ))] -
             cov[Z (lam i) (nu l), Z (lam k) (nu j); (P : Measure (Fin N → ℝ))]| ≤
              ε r * cov[Z alpha alpha, Z alpha alpha; (P : Measure (Fin N → ℝ))] := by
  obtain ⟨L, R, C, e, hC, hnonneg, hlim, hcompare⟩ :=
    rank_shortInterval_comparison lam nu alpha hal han A γ m hA hγ hγ₁
  have hevent : {r | e r < 1} ∈ 𝓝[>] (0 : ℝ) :=
    hlim (Iio_mem_nhds zero_lt_one)
  obtain ⟨r₀, hr₀, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hevent
  let K : ℝ := 2 * (2 * C + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨fun r => K * e r, r₀, hr₀, fun r hr => mul_nonneg hK (hnonneg r hr), ?_, ?_⟩
  · simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hlim
  intro h hh r hr N z P G hP hG hmono hclose hlocal Z
  let μ := (P : Measure (Fin N → ℝ))
  let D (a b : PositiveParameter) (n : Fin N) (w : Fin N → ℝ) (s t : ℝ) :=
    rankRevealIncrement μ (Z a b) n w s t
  have hmeas (a b : PositiveParameter) : Measurable (Z a b) :=
    rank_reveal_real_test_measurable hG a b
  have hb (a b : PositiveParameter) : ∃ B, ∀ w, |Z a b w| ≤ B :=
    rank_reveal_real_test_bounded a b hA hh hclose
  have her : e r ≤ 1 := (hsmall ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2, hr.1⟩).le
  have hcoef (n : Fin N) (i : Fin p) (j : Fin q) : |L (z n) h i * R (z n) h j| ≤ C :=
    (hcompare (z n) h hh).2.2.1 i j
  have havg (n : Fin N) (w : Fin N → ℝ) (s t : ℝ) (hst : t ≤ s) (i : Fin p) (j : Fin q) :
      0 ≤ D alpha alpha n w s t ∧
        |D (lam i) (nu j) n w s t - L (z n) h i * R (z n) h j * D alpha alpha n w s t| ≤
          e r * D alpha alpha n w s t := by
    have hp (v : Fin N → ℝ) :=
      (hcompare (z n) h hh).2.2.2 r hr.1
        (G (rankRevealInput n w t v)) (G (rankRevealInput n w s v))
        (hmono _ _ (rank_reveal_input_mono n w v hst))
        (hlocal n _ _ (fun _ hi => rank_reveal_input_eq_off n w v t s hi))
        (hclose _) (hclose _)
    obtain ⟨Bu, hBu⟩ := hb (lam i) (nu j)
    obtain ⟨Bv, hBv⟩ := hb alpha alpha
    exact rank_reveal_averaged_comparison μ (hmeas _ _) (hmeas _ _) hBu hBv n w s t
      (L (z n) h i * R (z n) h j) (e r) (fun v => (hp v).1) (fun v => (hp v).2 i j)
  intro i j k l
  obtain ⟨Bu, hBu⟩ := hb (lam i) (nu j)
  obtain ⟨Bv, hBv⟩ := hb (lam k) (nu l)
  obtain ⟨Bw, hBw⟩ := hb (lam i) (nu l)
  obtain ⟨Bx, hBx⟩ := hb (lam k) (nu j)
  obtain ⟨By, hBy⟩ := hb alpha alpha
  refine rank_reveal_covariance_budget P hP (Z (lam i) (nu j)) (Z (lam k) (nu l))
    (Z (lam i) (nu l)) (Z (lam k) (nu j)) (Z alpha alpha)
    (hmeas _ _) (hmeas _ _) (hmeas _ _) (hmeas _ _) (hmeas _ _)
    hBu hBv hBw hBx hBy ?_
  have hordered (n : Fin N) (w : Fin N → ℝ) (s t : ℝ) (hst : t ≤ s) :
      |D (lam i) (nu j) n w s t * D (lam k) (nu l) n w s t -
        D (lam i) (nu l) n w s t * D (lam k) (nu j) n w s t| ≤
          K * e r * (D alpha alpha n w s t) ^ 2 := by
    have hij := havg n w s t hst i j
    have hkl := havg n w s t hst k l
    have hil := havg n w s t hst i l
    have hkj := havg n w s t hst k j
    have hminor : (L (z n) h i * R (z n) h j) * (L (z n) h k * R (z n) h l) =
        (L (z n) h i * R (z n) h l) * (L (z n) h k * R (z n) h j) := by ring
    refine (rank_reveal_swapped_product_error hij.1 (hcoef n i j) (hcoef n k l)
      (hcoef n i l) (hcoef n k j) hminor hij.2 hkl.2 hil.2 hkj.2).trans ?_
    have he2 := mul_le_mul_of_nonneg_left her (hnonneg r hr.1)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp [K]
    nlinarith only [he2]
  intro _ n w s t
  rcases le_total t s with hst | hts
  · exact hordered n w s t hst
  · have hswap (a b : PositiveParameter) : D a b n w s t = -D a b n w t s :=
      rank_reveal_increment_swap μ (Z a b) n w s t
    change |D (lam i) (nu j) n w s t * D (lam k) (nu l) n w s t -
      D (lam i) (nu l) n w s t * D (lam k) (nu j) n w s t| ≤
        K * e r * (D alpha alpha n w s t) ^ 2
    simpa only [hswap, neg_mul_neg, neg_sq] using hordered n w t s hts

end FPPFluctuations.Landscape.Rank
