module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Space.PtNorm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeCurvature
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Frozen.Landscape.Defs.HasTiltedStripMinimum
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import FPPFluctuations.Frozen.Landscape.Defs.IsNearestTwentiethBase
public import FPPFluctuations.Frozen.Landscape.Defs.IsAdmissibleStripLength
public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripRow
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
import FPPFluctuations.Landscape.StripBrownian.StripLength
import FPPFluctuations.Curvature.Found.Useful.Defs
import FPPFluctuations.Landscape.Main.Lattice.Chart.Curvature
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Remainder
import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Convergence
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Tightness
import FPPFluctuations.Landscape.Main.Lattice.Currentline.Column
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import FPPFluctuations.Landscape.AiryRow.RowIdentity
import FPPFluctuations.Lattice.CorChart.PassageTime
import KPZDirectedLandscape.FieldProbability.Evaluation.DenseBorel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Corollary BM (landscape.tex lines 875–889): the rescaled profiles of the tilted strips converge
to two-sided Brownian motion of variance two. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u

namespace FPPFluctuations.Landscape.StripBrownian

open KPZDirectedLandscape FPPFluctuations.Landscape FPPFluctuations.Landscape.Lattice
open FPPFluctuations.Landscape.AiryRow

private theorem row_apply (n N : ℕ+) (q : ℝ) (j₀ : ℤ) (U : LatticeUnits) (w : Config 1) (x : ℝ) :
    tiltedStripRow n N q j₀ U w x =
      (linInterp (fun i => (⨅ j : ℤ, tiltedStripCost N q i j w).toReal)
          ((j₀ : ℝ) + U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * x) -
        (⨅ j : ℤ, tiltedStripCost N q j₀ j w).toReal) /
        (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  rw [tiltedStripRow, airyRow_gridInterp_apply]
  have h := km4_gridMix_apply_eq_linInterp (Ω := Unit)
    (fun i _ => ((⨅ j : ℤ, tiltedStripCost N q i j w).toReal -
      (⨅ j : ℤ, tiltedStripCost N q j₀ j w).toReal) /
        (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)))
    ((j₀ : ℝ) + U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * x) ()
  simp only [km4GridMix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h]
  simp only [linInterp]
  ring

/-- The row is measurable on the whole configuration space. -/
theorem measurable_tiltedStripRow (n N : ℕ+) (q : ℝ) (j₀ : ℤ) (U : LatticeUnits) :
    Measurable (tiltedStripRow n N q j₀ U) := by
  obtain ⟨D, _, _, _, hD⟩ :=
    FieldProbability.exists_countable_dense_field_eval_generators (X := ℝ) dense_univ
  change @Measurable _ _ _ (borel C(ℝ, ℝ)) _
  rw [hD, measurable_comap_iff]
  apply measurable_pi_iff.mpr
  have hcost (i j : ℤ) : Measurable (tiltedStripCost N q i j) := by
    unfold tiltedStripCost
    simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact (show Measurable (fun w => stripCost 0 (N : ℕ) w i j) from
      measurable_corTimeIn _ _ _).coe_ereal_ennreal.add_const _
  have hnode (i : ℤ) :
      Measurable (fun w => (⨅ j : ℤ, tiltedStripCost N q i j w).toReal) :=
    (Measurable.iInf (hcost i)).ereal_toReal
  intro x
  change Measurable (fun w => tiltedStripRow n N q j₀ U w (x : ℝ))
  simp_rw [row_apply, linInterp]
  exact (((hnode _).add (measurable_const.mul ((hnode _).sub (hnode _)))).sub
    (hnode _)).div_const _

private theorem row_eq_anchored (n N : ℕ+) (q : ℝ) (j₀ : ℤ) (U : LatticeUnits)
    (a b : Ioi (0 : ℝ)) (ha : (a : ℝ) = U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (hb : (b : ℝ) = U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
    (w : flatProfileLocus N q) :
    tiltedStripRow n N q j₀ U w.1 = anchoredFlatPath N q j₀ a b w := by
  ext x
  rw [row_apply, ← ha, ← hb]
  let f : ℤ → ℝ := fun i => tiltedStripProfile N q i ⟨w.1, w.2 i⟩
  change (linInterp f ((j₀ : ℝ) + (a : ℝ) * x) - f j₀) / (b : ℝ) =
    (linInterp f ((j₀ : ℝ) + (a : ℝ) * x) - linInterp f (j₀ : ℝ)) / (b : ℝ)
  rw [linInterp_intCast]

private theorem map_row (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (n N : ℕ+) (q : ℝ) (j₀ : ℤ) (U : LatticeUnits)
    (a b : Ioi (0 : ℝ)) (ha : (a : ℝ) = U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (hb : (b : ℝ) = U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q) :
    P.map (tiltedStripRow n N q j₀ U) =
      (P.comap Subtype.val).map (anchoredFlatPath N q j₀ a b) := by
  have hQ : (P.comap (Subtype.val : flatProfileLocus N q → Config 1)).map Subtype.val = P := by
    rw [map_comap_subtype_coe (km4_measurableSet_flatProfileLocus _ _),
      Measure.restrict_eq_self_of_ae_mem hfull]
  conv_lhs => rw [← hQ]
  rw [Measure.map_map (measurable_tiltedStripRow _ _ _ _ _) measurable_subtype_coe]
  congr 1
  funext w
  exact row_eq_anchored n N q j₀ U a b ha hb w

/-- If every admissible choice of `N` gives the limit `B`, so does an independent random one;
here the profile may depend on the sampled length in any way. -/
private theorem tendsto_random_length {Ω : Type u} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (B : ProbabilityMeasure C(ℝ, ℝ))
    (X : ℕ+ → ℕ+ → Config 1 → C(ℝ, ℝ)) (hX : ∀ n N, Measurable (X n N))
    (A : ℕ+ → ℕ+ → Prop) (hA : ∀ n, ∃ N, A n N)
    (h : ∀ N : ℕ+ → ℕ+, (∀ᶠ n in atTop, A n (N n)) →
      Tendsto (fun n => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1))
        (X n (N n)))
        atTop (𝓝 B))
    (W : Ω → Config 1) (N : ℕ+ → Ω → ℕ+) (hW : HasLaw W P (Q : Measure Ω))
    (hN : ∀ n, Measurable fun ω => (N n ω : ℕ))
    (hind : ∀ n, IndepFun W (fun ω => (N n ω : ℕ)) (Q : Measure Ω))
    (hadm : ∀ᶠ n in atTop, ∀ᵐ ω ∂(Q : Measure Ω), A n (N n ω)) :
    Tendsto (fun n => Q.map fun ω => X n (N n ω) (W ω)) atTop (𝓝 B) := by
  classical
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let c := ∫ x, f x ∂(B : Measure C(ℝ, ℝ))
  let v (n N : ℕ+) := ∫ w, f (X n N w) ∂P
  have hunif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ N, A n N → |v n N - c| < ε := by
    let S (n : ℕ+) : ℕ+ :=
      if hb : ∃ N, A n N ∧ ¬ |v n N - c| < ε then hb.choose else (hA n).choose
    have hS (n : ℕ+) : A n (S n) := by
      dsimp only [S]
      split_ifs with hb
      · exact hb.choose_spec.1
      · exact (hA n).choose_spec
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (h S (Eventually.of_forall hS)) f
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn N hAN
    by_contra hbad
    have hb : ∃ N, A n N ∧ ¬ |v n N - c| < ε := ⟨N, hAN, hbad⟩
    apply hb.choose_spec.2
    have hSn : S n = hb.choose := dite_eq_left hb
    rw [← hSn, ← Real.dist_eq]
    convert hn using 2
    exact (integral_map (hX n (S n)).aemeasurable
      f.continuous.measurable.aestronglyMeasurable).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε), hadm] with n hn hadmn
  let ν : Measure ℕ := (Q : Measure Ω).map fun ω => (N n ω : ℕ)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hN n).aemeasurable).2 inferInstance
  let T : Config 1 × ℕ → C(ℝ, ℝ) := fun p => X n (Nat.toPNat' p.2) p.1
  have hT : Measurable T := measurable_from_prod_countable_left fun m => hX n (Nat.toPNat' m)
  have hlaw : (Q : Measure Ω).map (fun ω => (W ω, (N n ω : ℕ))) = P.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable (hN n).aemeasurable).1 (hind n),
      hW.map_eq]
  have hfac : (fun ω => X n (N n ω) (W ω)) = T ∘ fun ω => (W ω, (N n ω : ℕ)) := by
    funext ω
    simp only [T, Function.comp_apply, PNat.coe_toPNat']
  have hpair : AEMeasurable (fun ω => (W ω, (N n ω : ℕ))) (Q : Measure Ω) :=
    hW.aemeasurable.prodMk (hN n).aemeasurable
  have hfT : Integrable (fun p => f (T p)) (P.prod ν) := by
    refine Integrable.of_bound (f.continuous.measurable.comp hT).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun p => f.norm_coe_le_norm _)
  have hval : (∫ x, f x ∂((Q.map fun ω => X n (N n ω) (W ω) : ProbabilityMeasure C(ℝ, ℝ)) :
      Measure C(ℝ, ℝ))) = ∫ m, v n (Nat.toPNat' m) ∂ν := by
    rw [ProbabilityMeasure.toMeasure_map, hfac,
      ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hpair, hlaw,
      integral_map hT.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_prod_symm _ hfT]
  have hae : ∀ᵐ m ∂ν, ‖v n (Nat.toPNat' m) - c‖ ≤ ε / 2 := by
    refine (ae_map_iff (hN n).aemeasurable (MeasurableSet.of_discrete)).2 ?_
    filter_upwards [hadmn] with ω hω
    rw [PNat.coe_toPNat', Real.norm_eq_abs]
    exact (hn _ hω).le
  have hvI : Integrable (fun m => v n (Nat.toPNat' m)) ν := hfT.integral_prod_right
  rw [hval, Real.dist_eq]
  change |(∫ m, v n (Nat.toPNat' m) ∂ν) - c| < ε
  have hc : (∫ _ : ℕ, c ∂ν) = c := by simp
  rw [← hc, ← integral_sub hvI (integrable_const c), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const hae).trans_lt ?_
  simp only [probReal_univ, mul_one]
  exact half_lt_self hε

theorem tilted_strip_profile_tendsto_brownian (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g) :
    ∃ hgC₂ : ContDiff ℝ 2 (slopeCost g),
      let chart : SmoothSlopeCost := ⟨g, hgC₂⟩
      ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P chart ζ σ)
        (hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ),
        let units := fun θ : Slope => latticeUnits chart σ θ (hσ.2.1 θ) (hg₂ θ)
        ∃ (c₀ : ℝ) (B : ProbabilityMeasure C(ℝ, ℝ)), 0 < c₀ ∧ isTwoSidedWienerVar2 B ∧
          ∀ (θ : ℕ+ → Slope) (k : ℕ+ → ℕ+), (∀ n, IsNearestTwentiethBase n (k n)) →
          ∀ (q : ℕ+ → ℝ) (j₀ : ℕ+ → ℤ),
            (∀ᶠ n in atTop, |q n - slopeTilt chart (θ n)| ≤
              c₀ * (((k n : ℕ) : ℝ) ^ 20) ^ (-(1 : ℝ) / 3)) →
            let Pw : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
            let X := fun (n N : ℕ+) => tiltedStripRow n N (q n) (j₀ n) (units (θ n))
            (∀ᶠ n in atTop, ∀ N : ℕ+, ∀ᵐ w ∂P, ∀ i : ℤ,
              has_tilted_strip_minimum N (q n) i w) ∧
            (∀ N : ℕ+ → ℕ+, (∀ᶠ n in atTop, IsAdmissibleStripLength ζ (k n) (N n)) →
              Tendsto (fun n => Pw.map (X n (N n))) atTop (𝓝 B)) ∧
            ∀ (Ω : Type u) [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
              (W : Ω → Config 1) (N : ℕ+ → Ω → ℕ+),
              HasLaw W P (Q : Measure Ω) →
              (∀ n, Measurable fun ω => (N n ω : ℕ)) →
              (∀ n, IndepFun W (fun ω => (N n ω : ℕ)) (Q : Measure Ω)) →
              (∀ᶠ n in atTop, ∀ᵐ ω ∂(Q : Measure Ω),
                IsAdmissibleStripLength ζ (k n) (N n ω)) →
              Tendsto (fun n => Q.map fun ω => X n (N n ω) (W ω)) atTop (𝓝 B) :=
  by
  have hU : UsefulLaw F := UsefulLaw.mk' hexp huse₀ huse
  obtain ⟨hC2, hcurv⟩ := km4_compact_slope_curvature F P hU hP g hg
  refine ⟨hC2, ?_⟩
  intro chart
  obtain ⟨ζ, σ, hσ, c₀, hc₀, hbm⟩ := km4_flat_paths_tendsto F P hU hP chart hg
  obtain ⟨c, _, hc, _, hcC⟩ := hcurv 1 zero_le_one
  have hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ := fun θ =>
    hc.trans_le (hcC θ (abs_le.mpr θ.2)).1
  refine ⟨ζ, σ, hσ, hg₂, ?_⟩
  intro units
  refine ⟨c₀, Brownian.brownianLaw 2 0, hc₀, (Single.isTwoSidedWienerVar2_iff_kp2 _).2
    (Brownian.is_two_sided_brownian_brownianLaw 2 0), ?_⟩
  intro θ k hk q j₀ hq Pw X
  obtain rfl : k = nearestPowerBase := funext fun n => (isNearestTwentiethBase_iff n (k n)).1 (hk n)
  have hfull : ∀ᶠ n in atTop, ∀ N : ℕ+, ∀ᵐ w ∂P, w ∈ flatProfileLocus N (q n) := by
    obtain ⟨δ, hδ, hchart⟩ := (km4_dual_taylor F P hU hP chart hg).1
    have hs : Tendsto (fun n : ℕ+ => ((nearestPowerBase n : ℕ) : ℝ) ^ 20) atTop atTop :=
      (tendsto_pow_atTop (by decide : 20 ≠ 0)).comp
        ((tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).comp
          km4_bpath_nearestPowerBase_atTop)
    have hsmall : Tendsto (fun n : ℕ+ =>
        c₀ * (((nearestPowerBase n : ℕ) : ℝ) ^ 20) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa only [neg_div, mul_zero, Function.comp_def] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hs).const_mul c₀
    filter_upwards [hq, hsmall.eventually (gt_mem_nhds hδ)] with n hn hn' N
    obtain ⟨v, hv, -⟩ := hchart (θ n) (q n) (hn.trans_lt hn')
    have hv' : |(v : ℝ)| ≤ 5 / 4 :=
      abs_le.mpr ⟨by simpa only [neg_div] using v.2.1.le, v.2.2.le⟩
    rw [← hv]
    exact (km4_flat_profile_domain F P hU hP chart hg v hv' N).2.1
  have hdet (N : ℕ+ → ℕ+)
      (hN : ∀ᶠ n in atTop, IsAdmissibleStripLength ζ (nearestPowerBase n) (N n)) :
      Tendsto (fun n => Pw.map (X n (N n))) atTop (𝓝 (Brownian.brownianLaw 2 0)) := by
    classical
    let m (n : ℕ+) : ℕ+ := if h : ∃ m : ℕ+, admissibleLayers ζ (nearestPowerBase n) m ∧
      N n = layerLength (nearestPowerBase n) m then h.choose else 1
    have hm : ∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (m n) ∧
        N n = layerLength (nearestPowerBase n) (m n) := by
      filter_upwards [hN] with n hn
      have h := (isAdmissibleStripLength_iff _ _ _).1 hn
      have he : m n = h.choose := dite_eq_left h
      rw [he]
      exact h.choose_spec
    obtain ⟨laws, hlaws, hlim⟩ := hbm hg₂ θ m q j₀ (by
      filter_upwards [hm, hq] with n hn hqn
      refine ⟨hn.1, hqn.trans_eq ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num)
    refine hlim.congr' ?_
    filter_upwards [hm, hlaws, hfull] with n hn hl hf
    apply Subtype.ext
    refine hl.trans ?_
    rw [← hn.2]
    exact (map_row P n (N n) (q n) (j₀ n) (units (θ n)) _ _ rfl rfl (hf (N n))).symm
  refine ⟨?_, hdet, ?_⟩
  · filter_upwards [hfull] with n hn N
    exact hn N
  · intro Ω _ Q W N hW hN hind hadm
    exact tendsto_random_length Q P _ X (fun n N => measurable_tiltedStripRow n N _ _ _)
      (fun n N => IsAdmissibleStripLength ζ (nearestPowerBase n) N)
      (fun n => exists_isAdmissibleStripLength ζ _) hdet W N hW hN hind hadm

end FPPFluctuations.Landscape.StripBrownian

end
