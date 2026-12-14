module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import KPZDirectedLandscape.Brownian.Glue.Law
import FPPFluctuations.Landscape.Main.Lattice.Bpath.MinimumTests
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Tightness
import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Landscape.Main.Lattice.Flattail.Interpolation
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Remainder
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Units.Equations
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Compact-open Brownian convergence of the anchored flat profiles in physical
units, conditional on the common comparison and variance of Lemma sigma
(Corollary BM, ls:875–889). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

private theorem bpath_price_nodes
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (N : ℕ+) (q : ℝ) (j : ℤ) (a b : Ioi (0 : ℝ))
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q)
    {m : ℕ} [Nonempty (Fin m)] (c : Fin m → ℝ) (y : Fin m → ℤ) :
    (∫ f : C(ℝ, ℝ), ⨅ i, c i + f ((y i : ℝ) / a) ∂(km4BpathLaw P N q j a b hfull : Measure C(ℝ, ℝ))) =
      (∫ w : flatProfileLocus N q, ⨅ i, (b : ℝ) * c i + flatProfilePath N q w (y i : ℤ) -
        flatProfilePath N q w 0 ∂P.comap Subtype.val) / b := by
  let R (v : ℤ → ℝ) := ⨅ i, (b : ℝ) * c i + v (y i) - v 0
  have hmR : Measurable R := Measurable.iInf fun i =>
    (measurable_const.add (measurable_pi_apply (y i))).sub (measurable_pi_apply 0)
  have hmtest : Measurable (fun f : C(ℝ, ℝ) => ⨅ i, c i + f ((y i : ℝ) / a)) :=
    Measurable.iInf fun i => (ContinuousMap.measurable_eval _).const_add _
  rw [km4_bpath_toMeasure_law,
    integral_map (km4_bpath_measurable_anchored N q j a b).aemeasurable hmtest.aestronglyMeasurable]
  have hnode (w : flatProfileLocus N q) :
      (⨅ i, c i + anchoredFlatPath N q j a b w ((y i : ℝ) / a)) =
        R (fun i : ℤ => flatProfilePath N q w (i + j : ℤ)) / b := by
    dsimp only [R]
    rw [km4_bpath_iInf_div _ b.2]
    congr 1
    funext i
    change c i + (flatProfilePath N q w ((j : ℝ) + (a : ℝ) * ((y i : ℝ) / a)) -
      flatProfilePath N q w j) / b =
      ((b : ℝ) * c i + flatProfilePath N q w (y i + j : ℤ) -
        flatProfilePath N q w (0 + j : ℤ)) / b
    rw [Int.cast_add, zero_add, show (a : ℝ) * ((y i : ℝ) / a) = y i by field_simp [a.2.ne'],
      add_comm (j : ℝ)]
    field_simp [b.2.ne']
    ring
  simp_rw [hnode, integral_div]
  apply congrArg (fun z : ℝ => z / b)
  simpa only [Function.comp_apply, R, Int.cast_zero] using
    ((km4_flatProfilePath_stationary F P hP N q hfull j).comp hmR).integral_eq

private theorem bpath_scale_ratio (u v t : ℝ) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    Real.sqrt (u * t ^ (2 / 3 : ℝ)) / (v * t ^ (1 / 3 : ℝ)) = Real.sqrt u / v := by
  rw [Real.sqrt_mul hu.le,
    Real.sqrt_eq_rpow (x := t ^ (2 / 3 : ℝ)), ← Real.rpow_mul ht.le,
    show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by ring]
  field_simp [(Real.rpow_pos_of_pos ht (1 / 3 : ℝ)).ne']

private theorem bpath_brownian_coefficient (s a b : ℝ) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (h : s ^ 2 * a / b ^ 2 = 2) : s * Real.sqrt (a / 2) / b = 1 := by
  have hh : (s * Real.sqrt (a / 2)) ^ 2 = b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have he := (div_eq_iff (pow_ne_zero 2 hb.ne')).mp h
    linarith only [he]
  have hp : 0 < s * Real.sqrt (a / 2) := mul_pos hs (Real.sqrt_pos.2 (by positivity))
  apply (div_eq_iff hb.ne').2
  rw [one_mul]
  exact (pow_left_inj₀ hp.le hb.le (by decide : 2 ≠ 0)).mp hh

private theorem bpath_moment_at_zero (μ : ProbabilityMeasure C(ℝ, ℝ))
    (hpin : ∀ᵐ f ∂(μ : Measure C(ℝ, ℝ)), f 0 = 0)
    (p : ℝ) (A : ℝ≥0)
    (hinc : ∀ z w,
      (∫⁻ f, ENNReal.ofReal (dist (f z) (f w) ^ p) ∂(μ : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal ((A : ℝ) * dist z w ^ (p / 2))) (x : ℝ) :
    (∫⁻ f, ENNReal.ofReal (|f x| ^ p) ∂(μ : Measure C(ℝ, ℝ))) ≤
      ENNReal.ofReal ((A : ℝ) * |x| ^ (p / 2)) := by
  have he : (fun f : C(ℝ, ℝ) => ENNReal.ofReal (|f x| ^ p)) =ᵐ[(μ : Measure C(ℝ, ℝ))]
      fun f => ENNReal.ofReal (dist (f x) (f 0) ^ p) := by
    filter_upwards [hpin] with f hf
    rw [hf, Real.dist_eq, sub_zero]
  rw [lintegral_congr_ae he]
  simpa only [Real.dist_eq, sub_zero] using hinc x 0

/-- Corollary BM from the stated output of Lemma sigma. -/
theorem km4_flat_paths_tendsto_of_inputs
    (h_km4_sigma : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1),
    ∃ (ζ : ProbeExponent) (σk : ℕ+ → Slope → ℝ) (c₀ : ℝ),
      (0 < c₀ ∧ ∃ c C a₀ β : ℝ, 0 < c ∧ 0 < C ∧ 0 < a₀ ∧ 0 < β ∧
    (∀ᶠ k in atTop, ∀ θ : Slope, c ≤ σk k θ ∧ σk k θ ≤ C) ∧
    ∀ (j : ℕ+) (R : ℝ), 0 < R → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ k in atTop, ∀ (θ : Slope) (m : ℕ+), admissibleLayers ζ k m →
        ∀ (q : ℝ), let n : ℝ := ((k : ℕ) : ℝ) ^ 20
          |q - slopeTilt g θ| ≤ c₀ * n ^ (-(1 : ℝ) / 3) →
          ∀ (y : Fin (j : ℕ) → ℤ),
            (∀ i, |(y i : ℝ)| ≤ R * n ^ ((2 : ℝ) / 3)) →
            (∀ i i', i < i' → n ^ ((2 : ℝ) / 3 - a₀) ≤ (y i' : ℝ) - y i) →
            ∀ u : Fin (j : ℕ) → ℝ,
              let N := layerLength k m
              let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
              let f := flatProfilePath N q
              let A := fun w => ⨅ i, u i + f w (y i) - f w 0
              MeasurableSet (flatProfileLocus N q) ∧ (∀ᵐ w ∂P, w ∈ flatProfileLocus N q) ∧
              Integrable A Q ∧
              |(∫ w, A w ∂Q) -
                ∫ B : C(ℝ, ℝ), ⨅ i, u i + σk k θ * B (y i)
                  ∂(Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ))| ≤
                D * n ^ ((1 : ℝ) / 3 - β)) ∧
      ∃ (σ : Slope → ℝ), is_sigma P g ζ σ ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ θ, |σk k θ - σ θ| < ε)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (c₀ : ℝ),
      0 < c₀ ∧ ∀ (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ),
        ∀ (θ : ℕ+ → Slope) (m : ℕ+ → ℕ+) (q : ℕ+ → ℝ)
          (j : ℕ+ → ℤ),
          (∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (m n) ∧
            |q n - slopeTilt g (θ n)| ≤
              c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3)) →
          ∃ laws : ℕ+ → ProbabilityMeasure C(ℝ, ℝ),
            (∀ᶠ n in atTop,
              let N := layerLength (nearestPowerBase n) (m n)
              let U := latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))
              (laws n : Measure _) = (P.comap Subtype.val).map
                (anchoredFlatPath N (q n) (j n)
                  ⟨U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3),
                    mul_pos U.transverse_pos (by positivity)⟩
                  ⟨U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3),
                    mul_pos U.height_pos (by positivity)⟩)) ∧
            Tendsto laws atTop (𝓝 (Brownian.brownianLaw 2 0)) := by
  classical
  obtain ⟨ζ, σk, c₀, ⟨hc₀, _, _, α, β, _, _, hα, hβ, _, hcompare⟩, σ, hσ, hσk⟩ :=
    h_km4_sigma F P _hU _hP g _hg
  refine ⟨ζ, σ, hσ, c₀, hc₀, ?_⟩
  intro hg₂ θ m q j hadm
  let k := nearestPowerBase
  let s (n : ℕ+) : ℝ := ((k n : ℕ) : ℝ) ^ 20
  let t (n : ℕ+) : ℝ := (n : ℕ)
  let N (n : ℕ+) := layerLength (k n) (m n)
  let U (n : ℕ+) := latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n))
  let a (n : ℕ+) : Ioi (0 : ℝ) := ⟨(U n).transverse * t n ^ (2 / 3 : ℝ),
    mul_pos (U n).transverse_pos (Real.rpow_pos_of_pos (by dsimp [t]; positivity) _)⟩
  let b (n : ℕ+) : Ioi (0 : ℝ) := ⟨(U n).height * t n ^ (1 / 3 : ℝ),
    mul_pos (U n).height_pos (Real.rpow_pos_of_pos (by dsimp [t]; positivity) _)⟩
  have hk : Tendsto k atTop atTop := km4_bpath_nearestPowerBase_atTop
  have ht : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hs : Tendsto s atTop atTop := (tendsto_pow_atTop (by decide : 20 ≠ 0)).comp (ht.comp hk)
  have ht₀ (n : ℕ+) : 0 < t n := by dsimp [t]; positivity
  have hs₀ (n : ℕ+) : 0 < s n := by dsimp [s]; positivity
  have htilt : ∀ᶠ n in atTop, |q n - slopeTilt g (θ n)| ≤ c₀ * s n ^ (-(1 : ℝ) / 3) := by
    filter_upwards [hadm] with n hn
    have he : s n ^ (-(1 : ℝ) / 3) = ((k n : ℕ) : ℝ) ^ (-(20 : ℝ) / 3) := by
      dsimp [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [he]
    exact hn.2
  obtain ⟨δ, hδ, hchart⟩ := (km4_dual_taylor F P _hU _hP g _hg).1
  have hdecay := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hs
  have hsmall : Tendsto (fun n => c₀ * s n ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero, Function.comp_def] using hdecay.const_mul c₀
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htilt.and (hsmall.eventually (gt_mem_nhds hδ)))
  have hchart' (n : ℕ+) (hn : K ≤ n) :
      ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q n = deriv (slopeCost g.1) v := by
    obtain ⟨v, hv, _⟩ := hchart (θ n) (q n) ((hK n hn).1.trans_lt (hK n hn).2)
    exact ⟨v, abs_le.mpr ⟨by simpa only [neg_div] using v.2.1.le, v.2.2.le⟩, hv.symm⟩
  have hfull (n : ℕ+) (hn : K ≤ n) : ∀ᵐ w ∂P, w ∈ flatProfileLocus (N n) (q n) := by
    obtain ⟨v, hv, he⟩ := hchart' n hn
    rw [he]
    exact (km4_flat_profile_domain F P _hU _hP g _hg v hv (N n)).2.1
  let laws (n : ℕ+) := if hn : K ≤ n then km4BpathLaw P (N n) (q n) (j n) (a n) (b n) (hfull n hn)
    else Brownian.brownianLaw 2 0
  refine ⟨laws, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop K] with n hn
    simp only [laws, dite_eq_left hn]
    exact km4_bpath_toMeasure_law P (N n) (q n) (j n) (a n) (b n) (hfull n hn)
  let l (r : ℕ) := Nat.succPNat (r + (K : ℕ))
  have hl (r : ℕ) : K ≤ l r := by change (K : ℕ) ≤ r + (K : ℕ) + 1; omega
  have hlTop : map l atTop = atTop := by
    have hl' : l = OrderIso.pnatIsoNat.symm ∘ (fun r : ℕ => r + (K : ℕ)) := rfl
    rw [hl', ← map_map, map_add_atTop_eq_nat, OrderIso.map_atTop]
  suffices hh : Tendsto (laws ∘ l) atTop (𝓝 (Brownian.brownianLaw 2 0)) by
    have hh' : Tendsto laws (map l atTop) (𝓝 (Brownian.brownianLaw 2 0)) := tendsto_map'_iff.mpr hh
    rwa [hlTop] at hh'
  let μ (r : ℕ) := km4BpathLaw P (N (l r)) (q (l r)) (j (l r)) (a (l r)) (b (l r)) (hfull _ (hl r))
  have hμ : laws ∘ l = μ := by
    funext r
    simp only [laws, Function.comp_apply, μ, dite_eq_left (hl r)]
  rw [hμ]
  have hlT : Tendsto l atTop atTop := hlTop.le
  obtain ⟨lo, hi, hlo, hhi, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let A := Real.sqrt hi / lo
  have hA : 0 < A := div_pos (Real.sqrt_pos.2 hhi) hlo
  have hAB (n : ℕ+) : Real.sqrt (a n) / (b n : ℝ) ≤ A := by
    change Real.sqrt ((U n).transverse * t n ^ (2 / 3 : ℝ)) /
      ((U n).height * t n ^ (1 / 3 : ℝ)) ≤ A
    rw [bpath_scale_ratio _ _ _ (U n).transverse_pos (U n).height_pos (ht₀ n)]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hbounds (θ n)).2.1)
      (U n).height_pos.le).trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hlo (hbounds (θ n)).2.2.1)
  obtain ⟨cc, C, γ, hcc, hC, hγ, htail⟩ := km4_flat_profile_tails F P _hU _hP g _hg
  have hmom (p : ℝ) (hp : 0 < p) : ∃ M : ℝ≥0, ∀ r x y,
      (∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ p) ∂(μ r : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal ((M : ℝ) * dist x y ^ (p / 2)) := by
    obtain ⟨M, hM⟩ := km4_bpath_moment_of_tail hcc hC hγ hp
    refine ⟨(M : ℝ≥0) * (A ^ p).toNNReal, fun r x y => ?_⟩
    have hraw (x y : ℝ) :
        (∫⁻ w, ENNReal.ofReal (|flatProfilePath (N (l r)) (q (l r)) w x -
          flatProfilePath (N (l r)) (q (l r)) w y| ^ p) ∂P.comap Subtype.val) ≤
          (M : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt |x - y|) ^ p) := by
      by_cases hxy : x = y
      · simp [hxy, Real.zero_rpow hp.ne']
      let Q := P.comap (Subtype.val : flatProfileLocus (N (l r)) (q (l r)) → Config 1)
      have hQ : Q.map Subtype.val = P := by
        rw [map_comap_subtype_coe (km4_measurableSet_flatProfileLocus _ _),
          Measure.restrict_eq_self_of_ae_mem (hfull _ (hl r))]
      have : IsProbabilityMeasure Q :=
        (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 (hQ ▸ ‹IsProbabilityMeasure P›)
      have hmeas : Measurable (fun w : flatProfileLocus (N (l r)) (q (l r)) =>
          flatProfilePath (N (l r)) (q (l r)) w x - flatProfilePath (N (l r)) (q (l r)) w y) :=
        ((ContinuousMap.measurable_eval x).comp (km4_measurable_flatProfilePath _ _)).sub
          ((ContinuousMap.measurable_eval y).comp (km4_measurable_flatProfilePath _ _))
      refine hM Q _ _ (Real.sqrt_pos.2 (abs_pos.mpr (sub_ne_zero.mpr hxy))) hmeas ?_
      obtain ⟨v, hv, he⟩ := hchart' _ (hl r)
      intro z hz
      have hf (q₀ : ℝ) (hq₀ : q₀ = deriv (slopeCost g.1) v) :
          (P.comap (Subtype.val : flatProfileLocus (N (l r)) q₀ → Config 1))
            {w | z * Real.sqrt |x - y| < |flatProfilePath (N (l r)) q₀ w x -
              flatProfilePath (N (l r)) q₀ w y|} ≤ ENNReal.ofReal (C * Real.exp (-(cc * z ^ γ))) := by
        subst q₀
        exact (htail v hv (N (l r)) z hz).2 x y hxy
      exact hf _ he
    refine (km4_bpath_law_increment_moment P _ _ _ _ _ (hfull _ (hl r)) p hp.le M hraw x y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg hA.le _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg (Real.sqrt_nonneg _) (b (l r)).2.le) (hAB (l r)) hp.le) M.coe_nonneg)
      (Real.rpow_nonneg dist_nonneg _)
  have hpin (r : ℕ) : ∀ᵐ f ∂(μ r : Measure C(ℝ, ℝ)), f 0 = 0 :=
    km4_bpath_law_pinned P _ _ _ _ _ (hfull _ (hl r))
  obtain ⟨M₄, h₄⟩ := hmom 4 (by norm_num)
  have htight := km4_bpath_tight_of_fourth_moment μ M₄
    (Eventually.of_forall fun r => ⟨hpin r, by simpa only [show (4 / 2 : ℝ) = 2 by norm_num] using h₄ r⟩)
  obtain ⟨M₂, h₂⟩ := hmom 2 (by norm_num)
  have h₂' (x : ℝ) : ∃ M : ℝ≥0, ∀ r,
      (∫⁻ f, ENNReal.ofReal (|f x| ^ (2 : ℝ)) ∂(μ r : Measure C(ℝ, ℝ))) ≤ M := by
    refine ⟨((M₂ : ℝ) * |x| ^ (2 / 2 : ℝ)).toNNReal, fun r => ?_⟩
    exact (bpath_moment_at_zero (μ r) (hpin r) 2 M₂ (h₂ r) x).trans_eq rfl
  apply km4_bpath_tendsto_of_price_tests μ htight hpin h₂'
  intro L hL x hx c
  let : Nonempty (Fin L) := hL
  let L' : ℕ+ := ⟨L, Nat.pos_of_ne_zero (fun e => by subst L; exact Fin.elim0 (Classical.choice hL))⟩
  let y (n : ℕ+) (i : Fin L) := round ((a n : ℝ) * x i)
  let X (n : ℕ+) (i : Fin L) := (y n i : ℝ) / a n
  let S (n : ℕ+) := σk (k n) (θ n) * Real.sqrt ((a n : ℝ) / 2) / b n
  have haTop : Tendsto (fun n => (a n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 2 / 3)).comp ht |>.const_mul_atTop hlo)
    exact mul_le_mul_of_nonneg_right (hbounds (θ n)).1 (Real.rpow_nonneg (ht₀ n).le _)
  have hX (i : Fin L) : Tendsto (fun n => X n i) atTop (𝓝 (x i)) :=
    km4_bpath_tendsto_round_div (fun n => (a n).2) haTop (x i)
  have hratio : Tendsto (fun n => s n / t n) atTop (𝓝 1) := km4_nearest_power_ratio
  have hrel (p : ℝ) : Tendsto (fun n => (s n / t n) ^ p) atTop (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using
      ((Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hratio)
  have hab (p : ℝ) : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (s n / t n) ^ p ∧ (s n / t n) ^ p < 2 :=
    ((hrel p).eventually (lt_mem_nhds (by norm_num))).and ((hrel p).eventually (gt_mem_nhds (by norm_num)))
  have haComp : ∀ᶠ n in atTop, lo / 2 * s n ^ (2 / 3 : ℝ) ≤ a n ∧
      (a n : ℝ) ≤ (2 * hi) * s n ^ (2 / 3 : ℝ) := by
    filter_upwards [hab (2 / 3)] with n hn
    rw [Real.div_rpow (hs₀ n).le (ht₀ n).le] at hn
    have H := Real.rpow_pos_of_pos (ht₀ n) (2 / 3 : ℝ)
    have h₁ := (lt_div_iff₀ H).mp hn.1
    have h₂ := (div_lt_iff₀ H).mp hn.2
    change lo / 2 * s n ^ (2 / 3 : ℝ) ≤ (U n).transverse * t n ^ (2 / 3 : ℝ) ∧ _
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left h₂.le hlo.le, mul_le_mul_of_nonneg_right (hbounds (θ n)).1 H.le]
    · change (U n).transverse * t n ^ (2 / 3 : ℝ) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left h₁.le hhi.le, mul_le_mul_of_nonneg_right (hbounds (θ n)).2.1 H.le]
  obtain ⟨R, hR, hgrid⟩ := km4_bpath_eventually_round_grid hα (by positivity : 0 < lo / 2)
    (by positivity : 0 < 2 * hi) hs₀ hs haComp x hx
  obtain ⟨D, hD, htest⟩ := hcompare L' R hR
  have hunit (n : ℕ+) : σ (θ n) * Real.sqrt ((a n : ℝ) / 2) / b n = 1 := by
    have he := ((km4_units P g ζ σ hσ hg₂).2.2 (θ n)).2.1
    change σ (θ n) ^ 2 * (U n).transverse / (U n).height ^ 2 = 2 at he
    have h₁ := bpath_brownian_coefficient _ _ _ (hσ.2.1 (θ n))
      (U n).transverse_pos (U n).height_pos he
    have he' : Real.sqrt ((a n : ℝ) / 2) / (b n : ℝ) =
        Real.sqrt ((U n).transverse / 2) / (U n).height := by
      change Real.sqrt (((U n).transverse * t n ^ (2 / 3 : ℝ)) / 2) /
        ((U n).height * t n ^ (1 / 3 : ℝ)) = _
      rw [show (U n).transverse * t n ^ (2 / 3 : ℝ) / 2 =
        ((U n).transverse / 2) * t n ^ (2 / 3 : ℝ) by ring]
      exact bpath_scale_ratio _ _ _ (by have := (U n).transverse_pos; positivity) (U n).height_pos (ht₀ n)
    rwa [mul_div_assoc, he', ← mul_div_assoc]
  have hS : Tendsto S atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hk.eventually (hσk (ε / A) (div_pos hε hA))] with n hn
    have he : S n - 1 = (σk (k n) (θ n) - σ (θ n)) * (Real.sqrt ((a n : ℝ) / 2) / b n) := by
      rw [← hunit n]
      dsimp [S]
      ring
    have hB : 0 ≤ Real.sqrt ((a n : ℝ) / 2) / (b n : ℝ) :=
      div_nonneg (Real.sqrt_nonneg _) (b n).2.le
    have hbound : Real.sqrt ((a n : ℝ) / 2) / (b n : ℝ) ≤ A :=
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by have ha₀ : 0 < (a n : ℝ) := (a n).2; linarith only [ha₀])) (b n).2.le).trans (hAB n)
    rw [Real.dist_eq, he, abs_mul, abs_of_nonneg hB]
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_lt ((lt_div_iff₀ hA).mp (hn (θ n)))
  obtain ⟨M₁, h₁⟩ := hmom 1 (by norm_num)
  let EB (n : ℕ+) := ∫ B : C(ℝ, ℝ), ⨅ i, c i + S n * B (X n i)
    ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  have hBlim := (km4_bpath_brownian_moving c x X S hS hX).comp hlT
  let Cmp (n : ℕ+) := (2 * D / lo) * s n ^ (-β)
  have hCmp : Tendsto Cmp atTop (𝓝 0) := by
    simpa only [Cmp, mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop hβ).comp hs).const_mul (2 * D / lo)
  have hCompareBound : ∀ᶠ n in atTop, D * s n ^ (1 / 3 - β : ℝ) / (b n : ℝ) ≤ Cmp n := by
    filter_upwards [hab (1 / 3)] with n hn
    rw [Real.div_rpow (hs₀ n).le (ht₀ n).le] at hn
    rw [sub_eq_add_neg, Real.rpow_add (hs₀ n)]
    have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos (ht₀ n) _)).mp hn.2
    apply (div_le_iff₀ (b n).2).2
    have hbound := mul_le_mul_of_nonneg_right (hbounds (θ n)).2.2.1
      (Real.rpow_nonneg (ht₀ n).le (1 / 3 : ℝ))
    change lo * t n ^ (1 / 3 : ℝ) ≤ (b n : ℝ) at hbound
    have hmid : D * s n ^ (1 / 3 : ℝ) ≤ (2 * D / lo) * (b n : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hlo).2
      nlinarith only [mul_le_mul_of_nonneg_left hh.le (mul_nonneg hD.le hlo.le),
        mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * D)]
    dsimp [Cmp]
    calc
      _ = (D * s n ^ (1 / 3 : ℝ)) * s n ^ (-β) := by ring
      _ ≤ ((2 * D / lo) * (b n : ℝ)) * s n ^ (-β) :=
        mul_le_mul_of_nonneg_right hmid (Real.rpow_nonneg (hs₀ n).le _)
      _ = _ := by ring
  have happrox : ∀ᶠ r in atTop,
      |(∫ f : C(ℝ, ℝ), ⨅ i, c i + f (X (l r) i) ∂(μ r : Measure C(ℝ, ℝ))) - EB (l r)| ≤ Cmp (l r) := by
    filter_upwards [hlT.eventually hgrid, (hk.comp hlT).eventually htest, hlT.eventually hadm,
      hlT.eventually htilt, hlT.eventually hCompareBound] with r hgr hte had htq he
    have hcomp := hte (θ (l r)) (m (l r)) had.1 (q (l r)) htq (y (l r)) hgr.1 hgr.2
      (fun i => (b (l r) : ℝ) * c i)
    rw [show μ r = km4BpathLaw P (N (l r)) (q (l r)) (j (l r)) (a (l r)) (b (l r)) (hfull _ (hl r)) from rfl,
      bpath_price_nodes F P _hP]
    dsimp only [EB, S]
    rw [← km4_bpath_brownian_price_scale _ _ _ (a (l r)).2 (b (l r)).2, ← sub_div, abs_div, abs_of_pos (b (l r)).2]
    exact (div_le_div_of_nonneg_right hcomp.2.2.2 (b (l r)).2.le).trans he
  have hround (i : Fin L) : Tendsto (fun r => dist (x i) (X (l r) i) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := x i)).dist ((hX i).comp hlT)
    rw [dist_self] at hh
    simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Function.comp_def] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hh
  have hsum : Tendsto (fun r => ∑ i, (M₁ : ℝ) * dist (x i) (X (l r) i) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => (hround i).const_mul (M₁ : ℝ))
  have herr : Tendsto (fun r => (∑ i, (M₁ : ℝ) * dist (x i) (X (l r) i) ^ (1 / 2 : ℝ)) + Cmp (l r))
      atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using hsum.add (hCmp.comp hlT)
  refine hBlim.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds herr (Eventually.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [happrox] with r hr
  have hI z := km4_bpath_integrable_eval_of_second (μ r) z
    (by obtain ⟨M, hM⟩ := h₂' z; exact lt_of_le_of_lt (hM r) ENNReal.coe_lt_top)
  have herror := km4_bpath_integral_price_error (μ r) c x (X (l r)) M₁ hI
    (fun z w => by simpa only [Real.rpow_one] using h₁ r z w)
  change dist (EB (l r)) (∫ f : C(ℝ, ℝ), ⨅ i, c i + f (x i) ∂(μ r : Measure C(ℝ, ℝ))) ≤ _
  rw [dist_comm, Real.dist_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add herror hr)

end FPPFluctuations.Landscape.Lattice
