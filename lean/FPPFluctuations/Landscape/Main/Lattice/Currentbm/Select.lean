module

public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Brownian
public import FPPFluctuations.Landscape.Main.Lattice.Cut.Profile
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import FPPFluctuations.Landscape.Main.Lattice.Currentbm.CutError
import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Functional
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Average
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Landscape.Main.Lattice.Grid.Ratio
import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Lattice.CorChart.PassageTime
import KPZDirectedLandscape.FieldProbability.Moving.Mapping
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Increments of the one-cut profile at the slope tilt (landscape.tex, ls:1059–1060): for a fixed
choice of continuation lengths, the scaled differences of the one-cut minima from the start `0`
converge in law to the increments of variance-two Brownian motion. By eq:cut they differ from the
increments of the flat factor of the combined strip by an error vanishing in probability, and that
flat factor converges to Brownian motion by Corollary BM. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- For a fixed admissible choice of continuation lengths, the scaled increments of the one-cut
profile at the slope tilt converge in law to the increments of variance-two Brownian motion. -/
theorem km4_cb_select_tendsto (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hBM : Km4FlatBrownian P g ζ σ hσ c₀)
    (θ : ℕ+ → Slope) (j m : ℕ+ → ℕ+)
    (hm : ∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (m n + j n))
    {l : ℕ} (x : Fin l → ℝ) (f : (Fin l → ℝ) →ᵇ ℝ) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    let a := fun n : ℕ+ => (U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let b := fun n : ℕ+ => (U (θ n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let r := fun n : ℕ+ => layerLength (nearestPowerBase n) (j n)
    let N := fun n : ℕ+ => layerLength (nearestPowerBase n) (m n)
    let Z := fun (n : ℕ+) (w : Config 1) (e : Fin l) =>
      ((oneCutProfile (r n) (N n) (slopeTilt g (θ n)) (round (a n * x e)) w).toReal -
        (oneCutProfile (r n) (N n) (slopeTilt g (θ n)) 0 w).toReal) / b n
    Tendsto (fun n => ∫ w, f (Z n w) ∂P) atTop
      (𝓝 (∫ B, f (fun e => B (x e)) ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)))) := by
  intro U a b r N Z
  let : PolishSpace C(ℝ, ℝ) := polishSpace_continuousMap_real ℝ
  obtain ⟨cU, CU, hcU, -, hUb⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  have hnat : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hpos (n : ℕ+) : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
  have ha_pos (n : ℕ+) : 0 < a n :=
    mul_pos (U (θ n)).transverse_pos (Real.rpow_pos_of_pos (hpos n) _)
  have hb_pos (n : ℕ+) : 0 < b n :=
    mul_pos (U (θ n)).height_pos (Real.rpow_pos_of_pos (hpos n) _)
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hnat).const_mul_atTop hcU)
    exact mul_le_mul_of_nonneg_right (hUb (θ n)).1 (Real.rpow_nonneg (hpos n).le _)
  -- the slope tilt lies in the range of the slope derivative
  obtain ⟨d₁, hd₁, hwin⟩ := km4_current_tilt_window F P hU hP g hg ζ σ hσ hg₂ c₀ hc₀
  have hv : ∀ᶠ n in atTop, ∃ v : ℝ, |v| ≤ 5 / 4 ∧
      slopeTilt g (θ n) = deriv (slopeCost g.1) v := by
    filter_upwards [hwin θ 0 (by rw [abs_zero]; exact hd₁.le)] with n hn
    simpa only [zero_mul, zero_div, sub_zero] using hn.2
  -- the flat factor of the combined strip
  let D : ℕ+ → ℕ+ := fun n => layerLength (nearestPowerBase n) (m n + j n)
  let aI : ℕ+ → Ioi (0 : ℝ) := fun n => ⟨a n, ha_pos n⟩
  let bI : ℕ+ → Ioi (0 : ℝ) := fun n => ⟨b n, hb_pos n⟩
  let X : ℕ+ → Config 1 → C(ℝ, ℝ) := fun n w => km4FlatFactor (D n) (slopeTilt g (θ n)) 0
    (aI n) (bI n) (fun i k => stripCost 0 (D n : ℕ) w i k)
  have hX (n : ℕ+) : Measurable (X n) := by
    refine (km4_measurable_flatFactor _ _ _ _ _).comp ?_
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => ?_
    exact (measurable_corTimeIn _ _ _ :
      Measurable (fun w : Config 1 => stripCost 0 (D n : ℕ) w i k))
  obtain ⟨laws, hlaws_eq, hlaws⟩ := hBM hg₂ θ (fun n => m n + j n)
    (fun n => slopeTilt g (θ n)) (fun _ => 0) (hm.mono fun n hn => ⟨hn, by
      rw [sub_self, abs_zero]
      exact mul_nonneg hc₀.le (Real.rpow_nonneg (by positivity) _)⟩)
  have hXlaw : ∀ᶠ n in atTop, P.map (X n) = (laws n : Measure C(ℝ, ℝ)) := by
    filter_upwards [hlaws_eq, hv] with n hn hvn
    obtain ⟨v, hv, hqv⟩ := hvn
    rw [hn]
    obtain ⟨hL, hfull, -, -⟩ := km4_flat_profile_domain F P hU hP g hg v hv (D n)
    rw [← hqv] at hL hfull
    have hval : (P.comap (Subtype.val : flatProfileLocus (D n) (slopeTilt g (θ n)) →
        Config 1)).map Subtype.val = P := by
      rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
    conv_lhs => rw [← hval]
    rw [Measure.map_map (hX n) measurable_subtype_coe]
    rfl
  -- readouts at the rounded starts
  let xs : ℕ+ → Fin l → ℝ := fun n e => (round (a n * x e) : ℝ) / a n
  have hxs : Tendsto xs atTop (𝓝 x) :=
    tendsto_pi_nhds.2 fun e => km4_bpath_tendsto_round_div ha_pos ha_top (x e)
  let Fev : (Fin l → ℝ) × C(ℝ, ℝ) → Fin l → ℝ := fun p e => p.2 (p.1 e)
  have hFev : Continuous Fev := continuous_pi fun e =>
    continuous_eval.comp (continuous_snd.prodMk ((continuous_apply e).comp continuous_fst))
  let Y : ℕ+ → Config 1 → Fin l → ℝ := fun n w => Fev (xs n, X n w)
  let Ψ : C(ℝ, ℝ) → Fin l → ℝ := fun B e => B (x e)
  have hΨ : Continuous Ψ := hFev.comp (Continuous.prodMk_right x)
  have hY (n : ℕ+) : Measurable (Y n) :=
    (hFev.comp (Continuous.prodMk_right (xs n))).measurable.comp (hX n)
  let ord := OrderIso.pnatIsoNat.symm
  let LX : ℕ+ → ProbabilityMeasure C(ℝ, ℝ) := fun n =>
    ProbabilityMeasure.map ⟨P, inferInstance⟩ (X n)
  have hLX : Tendsto LX atTop (𝓝 (Brownian.brownianLaw 2 0)) := by
    refine hlaws.congr' ?_
    filter_upwards [hXlaw] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    exact hn.symm
  let aC : ℕ → C(C(ℝ, ℝ), Fin l → ℝ) := fun k =>
    ⟨fun B => Fev (xs (ord k), B), hFev.comp (Continuous.prodMk_right _)⟩
  let bC : C(C(ℝ, ℝ), Fin l → ℝ) := ⟨Ψ, hΨ⟩
  have hmap := tendsto_map_of_locallyUniformly_tendsto (hLX.comp ord.tendsto_atTop) aC bC
    fun K hK => km4_tendstoUniformlyOn_of_continuous hFev (hxs.comp ord.tendsto_atTop) hK
  have hYd : TendstoInDistribution Y atTop Ψ (fun _ => P)
      (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
    refine ⟨fun n => (hY n).aemeasurable, hΨ.aemeasurable, ?_⟩
    rw [← ord.map_atTop]
    apply Filter.tendsto_map'_iff.mpr
    refine hmap.congr fun k => ProbabilityMeasure.toMeasure_injective ?_
    change (P.map (X (ord k))).map (aC k) = P.map (Y (ord k))
    rw [Measure.map_map (aC k).continuous.measurable (hX _)]
    rfl
  -- the one-cut increments are close to the flat-factor increments
  have hZm (n : ℕ+) : Measurable (Z n) := measurable_pi_iff.mpr fun e =>
    (((km4_measurable_oneCutProfile _ _ _ _).ereal_toReal).sub
      ((km4_measurable_oneCutProfile _ _ _ _).ereal_toReal)).div_const _
  obtain ⟨C, hC, hcut⟩ := km4_cb_cut_error F P hU hP g hg ζ
  have hcut' := km4_bpath_nearestPowerBase_atTop.eventually hcut
  let errT : ℕ+ → ℤ → Config 1 → ℝ := fun n i w =>
    (oneCutProfile (r n) (N n) (slopeTilt g (θ n)) i w).toReal -
      km4CbNode (D n : ℕ) (slopeTilt g (θ n)) i w
  let c : ℕ+ → ℝ := fun n => C * ((((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ 20) ^ ((1 : ℝ) / 12)
  have hcb : Tendsto (fun n => c n / b n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ+ => C * 2 ^ ((1 : ℝ) / 12) / cU *
        ((n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat).const_mul
          (C * 2 ^ ((1 : ℝ) / 12) / cU)
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (by positivity)
      (hb_pos n).le) ?_ hlim
    filter_upwards [km4_nearest_power_ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
      with n hn
    have hn' := hpos n
    have hKle : (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ 20 ≤ 2 * ((n : ℕ) : ℝ) :=
      ((div_lt_iff₀ hn').mp hn).le
    have hsplit : ((n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) =
        ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 12) / ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_sub hn']
      norm_num
    calc
      c n / b n ≤ C * (2 * ((n : ℕ) : ℝ)) ^ ((1 : ℝ) / 12) /
          (cU * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hKle (by norm_num)) hC.le) (by positivity)
          (mul_le_mul_of_nonneg_right (hUb (θ n)).2.2.1 (by positivity))
      _ = _ := by
        rw [hsplit, Real.mul_rpow (by norm_num) hn'.le]
        field_simp
  have hZY : Z - Y = fun n w e => (errT n (round (a n * x e)) w - errT n 0 w) / b n := by
    funext n w e
    have hpt : ((0 : ℤ) : ℝ) + a n * xs n e = ((round (a n * x e) : ℤ) : ℝ) := by
      simp only [xs, Int.cast_zero, zero_add]
      field_simp [(ha_pos n).ne']
    simp only [Pi.sub_apply, Z, Y, Fev, X, km4FlatFactor, ContinuousMap.coe_mk, errT, km4CbNode,
      aI, bI, hpt, linInterp_intCast]
    ring
  have hclose : TendstoInMeasure P (Z - Y) atTop 0 := by
    rw [hZY]
    refine km4_cb_tendstoInMeasure P (fun n e => errT n (round (a n * x e))) (fun n => errT n 0)
      b c hb_pos hcb ?_
    filter_upwards [hcut', hm] with n hn hmn
    have h1 := fun i => hn (θ n) (m n) (j n) hmn i
    exact ⟨fun e => ⟨(h1 _).2.1, (h1 _).2.2.1, (h1 _).2.2.2⟩, (h1 0).2.1, (h1 0).2.2.1,
      (h1 0).2.2.2⟩
  have hZd := tendstoInDistribution_of_tendstoInMeasure_sub Z Ψ hYd hclose
    (fun n => (hZm n).aemeasurable)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hZd.tendsto f
  change Tendsto (fun n => ∫ y, f y ∂(P.map (Z n))) atTop
    (𝓝 (∫ y, f y ∂((Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)).map Ψ))) at h
  rw [integral_map hΨ.aemeasurable f.continuous.aestronglyMeasurable] at h
  refine h.congr fun n => ?_
  exact integral_map (hZm n).aemeasurable f.continuous.aestronglyMeasurable

end FPPFluctuations.Landscape.Lattice
