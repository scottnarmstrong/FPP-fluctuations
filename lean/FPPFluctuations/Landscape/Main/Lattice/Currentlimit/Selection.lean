module

public import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Functional
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Brownian
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
public import FPPFluctuations.Landscape.Main.Lattice.Join.Locus
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Landscape.Main.Lattice.Backvalue.Readout
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Truncated
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Envelope
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Bound
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Identity
import FPPFluctuations.Landscape.Main.Lattice.Growth.LimitEnvelope
import FPPFluctuations.Landscape.Main.Lattice.Geometry.Limit
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Removing the truncation (landscape.tex, lines 1050–1058): for a fixed choice of continuation
lengths, the joint one-cut vectors converge in law to the backward readouts of the limit field
and an independent variance-two Brownian motion. On the lattice side the truncated minimum equals
the true one off an event of probability `O(Y⁻²)`; on the limit side it equals the backward
readout once the window exceeds the almost sure envelope. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The one-cut objective is continuous in the endpoint. -/
theorem km4_continuous_clObjective_apply (d : ℝ) (S X : C(ℝ, ℝ)) (o x : ℝ) :
    Continuous (clObjective d S X o x) :=
  ((X.continuous.comp (continuous_id.sub continuous_const)).add
    (continuous_const.mul (continuous_id.sub continuous_const))).sub S.continuous

/-- Shifting every value shifts the greatest lower bound. -/
theorem km4_isGLB_range_sub {f : ℝ → ℝ} {a : ℝ} (h : IsGLB (range f) a) (c : ℝ) :
    IsGLB (range fun y => f y - c) (a - c) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rintro _ ⟨y, rfl⟩
    linarith [h.1 ⟨y, rfl⟩]
  · have hlb : z + c ∈ lowerBounds (range f) := by
      rintro _ ⟨y, rfl⟩
      linarith [hz ⟨y, rfl⟩]
    linarith [h.2 hlb]

/-- On the limit side the truncated minimum is almost surely the backward readout once the
window is large. -/
theorem km4_limit_trunc_eventually (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+) (hs : StrictMono subseq)
    (hl : Tendsto (fun k => latticeLaw P (subseq k) g (θ (subseq k))
      (latticeUnits g σ (θ (subseq k)) (hσ.2.1 _) (hg₂ _))) atTop (𝓝 μ))
    (t : ℝ) (ht : 0 < t) (d : ℝ) {l : ℕ} (x : Fin l → ℝ) :
    ∀ᵐ w ∂(μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)),
      ∀ᶠ Y : ℕ in atTop, (fun e => clTrunc Y d (clRow w.1 ⟨t, ht⟩ (x e)) w.2 0 (x e)) =
        fun e => backReadout t ht d (x e) w := by
  have hgeo := km4_limit_geometry F P g ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl
  have hlow : ∀ᵐ w ∂(μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)),
      ∀ e, ∃ M : ℝ, ∀ y : ℝ, |y| - M ≤ w.2 y + d * (y - x e) - fieldAt w.1 0 t ht (x e) y := by
    rw [ae_all_iff]
    intro e
    filter_upwards [km4_limit_objective_lower F P g ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl t ht d
      (x e)] with w hw
    obtain ⟨M, hM⟩ := hw
    exact ⟨M, hM (x e) ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)⟩⟩
  filter_upwards [km4_ae_backReadout μ hgeo t ht d, hlow] with w hb hlo
  choose M hM using hlo
  have hev (e : Fin l) : ∀ᶠ Y : ℕ in atTop,
      clTrunc Y d (clRow w.1 ⟨t, ht⟩ (x e)) w.2 0 (x e) = backReadout t ht d (x e) w := by
    let O := clObjective d (clRow w.1 ⟨t, ht⟩ (x e)) w.2 0 (x e)
    have hO (y : ℝ) : O y = (w.2 y + d * y - fieldAt w.1 0 t ht (x e) y) - d * x e := by
      change w.2 (y - 0) + d * (y - x e) - fieldAt w.1 0 t ht (x e) y = _
      rw [sub_zero]
      ring
    have hglb : IsGLB (range O) (backReadout t ht d (x e) w) := by
      have h := km4_isGLB_range_sub (hb.2 (x e)) (d * x e)
      rw [add_sub_cancel_right] at h
      simpa only [← hO] using h
    have hW (y : ℝ) : |y| - M e ≤ O y := by
      rw [hO]
      linarith [hM e y]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (O 0 + M e)]
      with Y hY
    have h0 := hW 0
    rw [abs_zero] at h0
    exact km4_sInf_Icc_eq_of_isGLB (km4_continuous_clObjective_apply _ _ _ _ _) hglb
      ⟨by linarith, by linarith⟩ le_rfl hW hY
  exact (eventually_all.2 hev).mono fun Y hY => funext hY

/-- Convergence in law of the joint one-cut vectors for a fixed choice of continuation lengths
(ls:1046–1058). -/
theorem km4_current_select_tendsto (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (c₀ : ℝ) (hBM : Km4FlatBrownian P g ζ σ hσ c₀)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+) (hs : StrictMono subseq)
    (t : ℝ) (ht : 0 < t) (d : ℝ)
    (r m : ℕ+ → ℕ+) (hr : ∀ n, 2 ≤ (r n : ℕ)) {l : ℕ} (x : Fin l → ℝ) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    let a := fun n : ℕ+ => (U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let b := fun n : ℕ+ => (U (θ n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let q := fun n : ℕ+ => slopeTilt g (θ n) - d * b n / a n
    let j₀ := fun n : ℕ+ => round ((θ n : ℝ) * ((r n : ℕ) : ℝ))
    let i := fun (n : ℕ+) (e : Fin l) => round (a n * x e)
    let L := fun n : ℕ+ => (P.comap Subtype.val).map (km4CurrentVector n g (θ n) (U (θ n)) (r n)
      (layerLength (nearestPowerBase n) (m n)) (q n) (i n) (j₀ n))
    Tendsto (fun k => latticeLaw P (subseq k) g (θ (subseq k)) (U (θ (subseq k)))) atTop
      (𝓝 μ) →
    Tendsto (fun n : ℕ+ => ((r n : ℕ) : ℝ) / (n : ℕ)) atTop (𝓝 t) →
    (∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (m n) ∧
      |q n - slopeTilt g (θ n)| ≤
        c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3) ∧
      ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q n = deriv (slopeCost g.1) v) →
    ∀ f : (Fin l → ℝ) →ᵇ ℝ, Tendsto (fun k => ∫ y, f y ∂L (subseq k)) atTop
      (𝓝 (∫ w, f (fun e => backReadout t ht d (x e) w) ∂(μ : Measure Field).prod
        (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)))) := by
  intro U a b q j₀ i L hl hrt hm f
  let Q := (μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let Ψ := fun (Y : ℝ) (w : Field × C(ℝ, ℝ)) (e : Fin l) =>
    clTrunc Y d (clRow w.1 ⟨t, ht⟩ (x e)) w.2 0 (x e)
  let Φ := fun (Y : ℝ) (n : ℕ+) (w : Config 1) (e : Fin l) => clTrunc Y d
      (km4StripLine n g (θ n) (U (θ n)) (r n) (hr n) (i n e) w)
      (km4FlatFactor (layerLength (nearestPowerBase n) (m n)) (q n) (j₀ n)
        ⟨a n, mul_pos (U (θ n)).transverse_pos (by positivity)⟩
        ⟨b n, mul_pos (U (θ n)).height_pos (by positivity)⟩
        (fun i j => stripCost 0 (layerLength (nearestPowerBase n) (m n) : ℕ)
          (translate (vtx (r n : ℕ) 0) w) i j))
      (((j₀ n : ℝ) - (θ n : ℝ) * ((r n : ℕ) : ℝ)) / a n) ((i n e : ℝ) / a n)
  have hT (Y : ℝ) (hY : 0 ≤ Y) : (∀ n, Measurable (Φ Y n)) ∧ Measurable (Ψ Y) ∧
      Tendsto (fun k => ∫ w, f (Φ Y (subseq k) w) ∂P) atTop (𝓝 (∫ w, f (Ψ Y w) ∂Q)) := by
    obtain ⟨h1, h2, h3⟩ := km4_current_trunc_tendsto F P g ζ σ hσ hg₂ hU hP hg c₀ hBM θ μ subseq
      hs t ht d Y hY r m hr x hl hrt hm
    exact ⟨h1, h2, h3 f⟩
  -- the limit side
  have hlim : Tendsto (fun Y : ℕ => ∫ w, f (Ψ Y w) ∂Q) atTop
      (𝓝 (∫ w, f (fun e => backReadout t ht d (x e) w) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun Y => (f.continuous.measurable.comp (hT Y (Nat.cast_nonneg Y)).2.1).aestronglyMeasurable)
      (integrable_const _) (fun Y => ae_of_all _ fun w => f.norm_coe_le_norm _) ?_
    filter_upwards [km4_limit_trunc_eventually F P g ζ σ hσ hg₂ hU hP hg θ μ subseq hs hl t ht d x]
      with w hw
    exact tendsto_nhds_of_eventually_eq (hw.mono fun Y hY => congrArg f hY)
  -- the lattice side
  let R : ℝ := 1 + ∑ e, |x e|
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => abs_nonneg (x e))
  have hxR (e : Fin l) : |x e| + 1 ≤ R := by
    have := Finset.single_le_sum (f := fun e => |x e|) (fun e _ => abs_nonneg (x e))
      (Finset.mem_univ e)
    dsimp only [R]
    linarith
  obtain ⟨C, hC, hev⟩ := km4_current_envelope F P g ζ σ hσ hg₂ hU hP hg t d R ht hR
  obtain ⟨cU, CU, hcU, -, hUb⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  have hnat : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hpos (n : ℕ+) : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
  have ha_pos (n : ℕ+) : 0 < a n :=
    mul_pos (U (θ n)).transverse_pos (Real.rpow_pos_of_pos (hpos n) _)
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hnat).const_mul_atTop hcU)
    exact mul_le_mul_of_nonneg_right (hUb (θ n)).1 (Real.rpow_nonneg (hpos n).le _)
  have hsub : Tendsto subseq atTop atTop := by
    let o := OrderIso.pnatIsoNat
    have ho := ((o.strictMono.comp hs).comp o.symm.strictMono).tendsto_atTop
    simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
      o.symm.tendsto_atTop.comp (ho.comp o.tendsto_atTop)
  -- the truncation cost on the lattice
  have hclose (Y : ℝ) (hY : 1 ≤ Y) : ∀ᶠ n in atTop,
      |∫ y, f y ∂L n - ∫ w, f (Φ Y n w) ∂P| ≤ 2 * ‖f‖ * (l * C / Y) := by
    filter_upwards [hev, hm, hrt.eventually (lt_mem_nhds (by linarith : t / 2 < t)),
      hrt.eventually (gt_mem_nhds (by linarith : t < 2 * t)), ha_top.eventually_ge_atTop 1]
      with n hn hmn hr1 hr2 ha1
    obtain ⟨-, -, hq⟩ := hmn
    have hj₀ : |(j₀ n : ℝ) - (θ n : ℝ) * ((r n : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round _
    have hiR (e : Fin l) : |(i n e : ℝ) / a n| ≤ R := by
      have h := abs_sub_round (a n * x e)
      have hp := ha_pos n
      refine le_trans ?_ (hxR e)
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have h2 : |(i n e : ℝ)| ≤ |a n * x e| + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (i n e : ℝ) (a n * x e)
        rw [abs_sub_comm] at h
        dsimp only [i] at this ⊢
        linarith
      rw [abs_mul, abs_of_pos hp] at h2
      nlinarith [abs_nonneg (x e)]
    have hex (e : Fin l) := hn (θ n) (r n) (layerLength (nearestPowerBase n) (m n)) (hr n)
      (j₀ n) (i n e) hq hr1.le hr2.le hj₀ (hiR e)
    choose W V hWm hVm hW0 hV0 hmom hae using hex
    let B : Set (Config 1) := ⋃ e, {w | Y ≤ V e w + W e w}
    have hBm : MeasurableSet B :=
      MeasurableSet.iUnion fun e => measurableSet_le measurable_const ((hVm e).add (hWm e))
    have hPB : P.real B ≤ l * C / Y := by
      have hY0 : (0 : ℝ) < Y := by linarith
      have h1 : P B ≤ ENNReal.ofReal (l * (C / Y ^ 2)) := by
        refine (measure_iUnion_fintype_le P _).trans ?_
        calc ∑ e, P {w | Y ≤ V e w + W e w} ≤ ∑ _e : Fin l, ENNReal.ofReal (C / Y ^ 2) :=
              Finset.sum_le_sum fun e _ =>
                km4_measure_le_of_sq_moment P ((hVm e).add (hWm e)) hY0 (hmom e)
          _ = ENNReal.ofReal (l * (C / Y ^ 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg l), ENNReal.ofReal_natCast]
      have h2 : P.real B ≤ l * (C / Y ^ 2) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) h1
      refine h2.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hY0 (by nlinarith)
    obtain ⟨v, hv, hqv⟩ := hq
    have hloc := km4_current_locus F P hU hP g hg v hv (r n)
      (layerLength (nearestPowerBase n) (m n)) (i n)
    rw [← hqv] at hloc
    have hglb := km4_current_vector_isGLB F P hU hP g hg n (θ n) (U (θ n)) (r n)
      (layerLength (nearestPowerBase n) (m n)) (hr n) (j₀ n) d (i n) ⟨v, hv, hqv⟩
    have hgood : ∀ᵐ w ∂P, ∀ hw : w ∈ km4CurrentLocus (r n)
        (layerLength (nearestPowerBase n) (m n)) (q n) (i n), w ∉ B →
        km4CurrentVector n g (θ n) (U (θ n)) (r n) (layerLength (nearestPowerBase n) (m n))
          (q n) (i n) (j₀ n) ⟨w, hw⟩ = Φ Y n w := by
      filter_upwards [hglb, ae_all_iff.2 hae] with w hgw hen hw hnB
      obtain ⟨hw', hgw⟩ := hgw
      funext e
      have hVW : V e w + W e w < Y := by
        simp only [B, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnB
        exact hnB e
      obtain ⟨hlow, hup⟩ := hen e
      have ho := hlow ((((j₀ n : ℝ) - (θ n : ℝ) * ((r n : ℕ) : ℝ)) / a n))
      have hy₀ : (((j₀ n : ℝ) - (θ n : ℝ) * ((r n : ℕ) : ℝ)) / a n) ∈ Icc (-Y) Y := by
        refine abs_le.mp (by linarith)
      exact (km4_sInf_Icc_eq_of_isGLB (km4_continuous_clObjective_apply _ _ _ _ _) (hgw e) hy₀
        hup hlow hVW).symm
    exact (km4_integral_map_comap_close P hloc.1 hloc.2
      (km4_current_vector_measurable _ _ _ _ _ _ _ _ _) ((hT Y (by linarith)).1 n) hBm hgood
      f).trans (mul_le_mul_of_nonneg_left hPB (by positivity))
  -- the three-term estimate
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨Y, hY1, hYc, hYl⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖ * (l * C))).eventually
      (gt_mem_nhds hε3)).and (hlim.eventually (Metric.ball_mem_nhds _ hε3)))).exists
  have hY1' : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  filter_upwards [hsub.eventually (hclose Y hY1'),
    (hT Y (by linarith)).2.2.eventually (Metric.ball_mem_nhds _ hε3)] with k hk hk'
  simp only [Real.dist_eq] at hk' hYl
  rw [Real.dist_eq]
  have h3 : 2 * ‖f‖ * (l * C / Y) < ε / 3 := by
    rw [← mul_div_assoc]
    exact hYc
  calc |∫ y, f y ∂L (subseq k) - ∫ w, f (fun e => backReadout t ht d (x e) w) ∂Q|
      ≤ |∫ y, f y ∂L (subseq k) - ∫ w, f (Φ Y (subseq k) w) ∂P| +
        (|∫ w, f (Φ Y (subseq k) w) ∂P - ∫ w, f (Ψ Y w) ∂Q| +
        |∫ w, f (Ψ Y w) ∂Q - ∫ w, f (fun e => backReadout t ht d (x e) w) ∂Q|) :=
        (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add (hk.trans_lt h3) (add_lt_add hk' hYl)
    _ = ε := by ring

end FPPFluctuations.Landscape.Lattice
