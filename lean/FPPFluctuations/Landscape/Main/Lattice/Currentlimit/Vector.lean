module

public import FPPFluctuations.Landscape.Main.Lattice.Join.Mixture
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Brownian
public import FPPFluctuations.Landscape.Main.Lattice.Currentgrid.RoundedLayers
public import FPPFluctuations.Landscape.Main.Lattice.Backvalue.Readout
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Selection
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Average
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Bound
import FPPFluctuations.Landscape.Main.Lattice.Currentgrid.Admissibility
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import KPZDirectedLandscape.FieldProbability.Means.Convergence
import KPZDirectedLandscape.FieldProbability.Means.Tails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Passage to the limit for the current vector (landscape.tex, lines 1036–1058): along a
subsequence on which the lattice laws converge, the mixture laws of the joint one-cut vector
converge in law and in first moments to the law of the continuum backward readouts. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The mixture laws of the current vector converge jointly in law and in first moments to the
backward readouts of the limit field and an independent variance-two Brownian motion
(ls:1036–1058). -/
theorem km4_current_vector_tendsto (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hBM : Km4FlatBrownian P g ζ σ hσ c₀) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq →
      Tendsto (fun k => latticeLaw P (subseq k) g (θ (subseq k)) (U (θ (subseq k)))) atTop
        (𝓝 μ) →
      ∀ (t : ℝ) (ht : 0 < t) (d : ℝ), |d| ≤ d₁ →
      ∀ j : ℕ+ → ℕ+, (∀ᶠ n in atTop, (j n : ℕ) = currentCutLayers n ⟨t, ht⟩) →
      ∀ {l : ℕ} (x : Fin l → ℝ),
        let L := fun n => km4CurrentMixture P n g (θ n) (U (θ n)) ζ (j n) d x
        let Q := (μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
        (∀ᶠ n in atTop, IsProbabilityMeasure (L n)) ∧
        (∀ f : (Fin l → ℝ) →ᵇ ℝ, Tendsto (fun k => ∫ y, f y ∂L (subseq k)) atTop
          (𝓝 (∫ w, f (fun e => backReadout t ht d (x e) w) ∂Q))) ∧
        ∀ e, (∀ᶠ k in atTop, Integrable (fun y => y e) (L (subseq k))) ∧
          Integrable (backReadout t ht d (x e)) Q ∧
          Tendsto (fun k => ∫ y, y e ∂L (subseq k)) atTop
            (𝓝 (∫ w, backReadout t ht d (x e) w ∂Q)) := by
  intro U
  obtain ⟨d₁, hd₁, hwin⟩ := km4_current_tilt_window F P hU hP g hg ζ σ hσ hg₂ c₀ hc₀
  refine ⟨d₁, hd₁, ?_⟩
  intro θ μ subseq hs hl t ht d hd j hj l x L Q
  -- the data of the mixture
  let k := fun n : ℕ+ => nearestPowerBase n
  let M := fun n : ℕ+ => respLayers ζ (k n)
  let s := fun n : ℕ+ => Finset.Ico (M n - 1) (2 * M n - (j n : ℕ) - 1)
  let r := fun n : ℕ+ => layerLength (k n) (j n)
  let a := fun n : ℕ+ => (U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let b := fun n : ℕ+ => (U (θ n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let q := fun n : ℕ+ => slopeTilt g (θ n) - d * b n / a n
  let i := fun (n : ℕ+) (e : Fin l) => round (a n * x e)
  let j₀ := fun n : ℕ+ => round ((θ n : ℝ) * ((r n : ℕ) : ℝ))
  let ν := fun (n : ℕ+) (m : ℕ) => (P.comap Subtype.val).map (km4CurrentVector n g (θ n)
    (U (θ n)) (r n) (layerLength (k n) m.succPNat) (q n) (i n) (j₀ n))
  have hLdef (n : ℕ+) : L n = ((s n).card : ℝ≥0∞)⁻¹ • ∑ m ∈ s n, ν n m := rfl
  have hqw : ∀ᶠ n in atTop, |q n - slopeTilt g (θ n)| ≤
      c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3) ∧
      ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q n = deriv (slopeCost g.1) v := hwin θ d hd
  obtain ⟨hgrid, htime, -⟩ := km4_current_grid ζ ⟨t, ht⟩
  have hJ : ∀ᶠ n in atTop, 0 < (j n : ℕ) ∧ (j n : ℕ) < M n := by
    filter_upwards [hgrid, hj] with n hn hjn
    rw [hjn]
    exact ⟨hn.1, hn.2.1⟩
  have hne : ∀ᶠ n in atTop, (s n).Nonempty := hJ.mono fun n hn => by
    simp only [s, Finset.nonempty_Ico]
    omega
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (L n) := by
    filter_upwards [hJ, hqw] with n hn hqn
    exact km4_current_mixture_isProbabilityMeasure F P hU hP g hg n (θ n) (U (θ n)) ζ (j n) d x
      hn.2 hqn.2
  have hνprob : ∀ᶠ n in atTop, ∀ m, IsProbabilityMeasure (ν n m) := by
    filter_upwards [hqw] with n hqn m
    exact km4_current_vector_law_isProbabilityMeasure F P hU hP g hg n (θ n) (U (θ n)) (r n) _
      (q n) (i n) (j₀ n) hqn.2
  have hnat : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hrt : Tendsto (fun n => ((r n : ℕ) : ℝ) / (n : ℕ)) atTop (𝓝 t) := by
    refine htime.congr' ?_
    filter_upwards [hj] with n hn
    change _ = ((((j n : ℕ) * ((k n : ℕ+) : ℕ) ^ 19 : ℕ) : ℝ)) / _
    push_cast
    rw [hn]
  have hr2 : ∀ᶠ n in atTop, 2 ≤ (r n : ℕ) := by
    filter_upwards [hrt.eventually (lt_mem_nhds (half_lt_self ht)),
      hnat.eventually_gt_atTop (4 / t)] with n h1 h2
    have hn0 : (0 : ℝ) < (n : ℕ) := by positivity
    have h3 : t / 2 * (n : ℕ) < (r n : ℕ) := by rwa [lt_div_iff₀ hn0] at h1
    have h4 : 4 / t * t = 4 := div_mul_cancel₀ _ ht.ne'
    have h5 : (2 : ℝ) < (r n : ℕ) := by nlinarith
    exact_mod_cast h5.le
  let rr : ℕ+ → ℕ+ := fun n => ⟨max 2 (r n : ℕ), lt_max_of_lt_left two_pos⟩
  have hrr (n : ℕ+) : 2 ≤ (rr n : ℕ) := le_max_left _ _
  have hrr_eq : ∀ᶠ n in atTop, rr n = r n := hr2.mono fun n hn => PNat.eq (max_eq_right hn)
  have hrrt : Tendsto (fun n => ((rr n : ℕ) : ℝ) / (n : ℕ)) atTop (𝓝 t) :=
    hrt.congr' (hrr_eq.mono fun n hn => by
      change _ = ((rr n : ℕ) : ℝ) / _
      rw [hn])
  have hsub : Tendsto subseq atTop atTop := by
    let o := OrderIso.pnatIsoNat
    have ho := ((o.strictMono.comp hs).comp o.symm.strictMono).tendsto_atTop
    simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
      o.symm.tendsto_atTop.comp (ho.comp o.tendsto_atTop)
  -- convergence in law, through the farthest continuation length
  have hweak : ∀ f : (Fin l → ℝ) →ᵇ ℝ, Tendsto (fun k => ∫ y, f y ∂L (subseq k)) atTop
      (𝓝 (∫ w, f (fun e => backReadout t ht d (x e) w) ∂Q)) := by
    intro f
    set c := ∫ w, f (fun e => backReadout t ht d (x e) w) ∂Q
    have hsel (n : ℕ+) : ∃ m : ℕ, (s n).Nonempty → m ∈ s n ∧
        ∀ m' ∈ s n, |∫ y, f y ∂ν n m' - c| ≤ |∫ y, f y ∂ν n m - c| := by
      by_cases h : (s n).Nonempty
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (s n) (fun m => |∫ y, f y ∂ν n m - c|) h
        exact ⟨m, fun _ => ⟨hm, hmax⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose ms hms using hsel
    let msel : ℕ+ → ℕ+ := fun n => (ms n).succPNat
    let Lsel := fun n : ℕ+ => (P.comap Subtype.val).map (km4CurrentVector n g (θ n) (U (θ n))
      (rr n) (layerLength (k n) (msel n)) (q n) (i n) (round ((θ n : ℝ) * ((rr n : ℕ) : ℝ))))
    have hadm : ∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (msel n) ∧
        |q n - slopeTilt g (θ n)| ≤
          c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3) ∧
        ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q n = deriv (slopeCost g.1) v := by
      filter_upwards [hne, hqw] with n hn hqn
      have hm := (hms n hn).1
      simp only [s, Finset.mem_Ico] at hm
      have hMn : M n = respLayers ζ (nearestPowerBase n) := rfl
      refine ⟨⟨?_, ?_⟩, hqn⟩ <;> simp only [msel, Nat.succPNat_coe] <;> omega
    have hlim : Tendsto (fun k => ∫ y, f y ∂Lsel (subseq k)) atTop (𝓝 c) :=
      km4_current_select_tendsto F P g ζ σ hσ hg₂ hU hP hg c₀ hBM θ μ subseq hs t ht d rr msel
        hrr x hl hrrt hadm f
    have hbound : ∀ᶠ n in atTop, |∫ y, f y ∂L n - c| ≤ |∫ y, f y ∂Lsel n - c| := by
      filter_upwards [hne, hνprob, hrr_eq] with n hn hνn hrn
      rw [hLdef n, km4_integral_avg_measure (s n) (ν n) (fun m _ => hνn m) f]
      have hsame : Lsel n = ν n (ms n) := by
        change (P.comap Subtype.val).map (km4CurrentVector n g (θ n) (U (θ n)) (rr n) _ (q n)
          (i n) (round ((θ n : ℝ) * ((rr n : ℕ) : ℝ)))) = _
        rw [hrn]
      rw [hsame]
      exact km4_abs_avg_sub_le (fun m => ∫ y, f y ∂ν n m) c (hms n hn).1 (hms n hn).2
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ((hsub.eventually hbound).mono fun k hk => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim))
    simpa only [Real.norm_eq_abs] using hk
  refine ⟨hprob, hweak, fun e => ?_⟩
  -- uniform second moments of the mixture
  let R : ℝ := 1 + ∑ e, |x e|
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => abs_nonneg (x e))
  have hxR (e : Fin l) : |x e| + 1 ≤ R := by
    have := Finset.single_le_sum (f := fun e => |x e|) (fun e _ => abs_nonneg (x e))
      (Finset.mem_univ e)
    dsimp only [R]
    linarith
  obtain ⟨C, hC, hmom⟩ := km4_current_vector_moment F P g ζ σ hσ hg₂ hU hP hg t d R ht hR
  obtain ⟨cU, CU, hcU, -, hUb⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hnat).const_mul_atTop hcU)
    exact mul_le_mul_of_nonneg_right (hUb (θ n)).1 (Real.rpow_nonneg (by positivity) _)
  have hLmom : ∀ᶠ n in atTop, ∀ e, ∫⁻ y, ENNReal.ofReal (y e ^ 2) ∂L n ≤ ENNReal.ofReal C := by
    filter_upwards [hmom, hne, hqw, hrt.eventually (lt_mem_nhds (half_lt_self ht)),
      hrt.eventually (gt_mem_nhds (by linarith : t < 2 * t)), hr2, ha_top.eventually_ge_atTop 1]
      with n hn hne hqn h1 h2 hr2n ha1 e
    have hj₀ : |(j₀ n : ℝ) - (θ n : ℝ) * ((r n : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round _
    have hiR (e : Fin l) : |(i n e : ℝ) / a n| ≤ R := (km4_abs_round_div_le ha1 (x e)).trans (hxR e)
    rw [hLdef n]
    exact km4_lintegral_avg_measure_le hne (ν n) _ _ fun m _ =>
      hn (θ n) (r n) (layerLength (k n) m.succPNat) hr2n (j₀ n) (i n) hqn.2 h1.le h2.le hj₀ hiR e
  -- uniform integrability along the subsequence
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hsub.eventually (hprob.and hLmom))
  let idx : ℕ → ℕ+ := fun m => ⟨(K₀ : ℕ) + m, by positivity⟩
  have hidx (m : ℕ) : K₀ ≤ idx m := show (K₀ : ℕ) ≤ K₀ + m by omega
  have hidx_back (k : ℕ+) (hk : K₀ ≤ k) : idx ((k : ℕ) - K₀) = k :=
    PNat.eq (show (K₀ : ℕ) + ((k : ℕ) - K₀) = k by have : (K₀ : ℕ) ≤ k := hk; omega)
  have hidx_top : Tendsto idx atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => show (b : ℕ) ≤ K₀ + m by omega⟩
  have hback : Tendsto (fun k : ℕ+ => (k : ℕ) - K₀) atTop atTop :=
    (tendsto_sub_atTop_nat K₀).comp tendsto_PNat_val_atTop_atTop
  let μs : ℕ → ProbabilityMeasure (Fin l → ℝ) := fun m =>
    ⟨L (subseq (idx m)), (hK₀ _ (hidx m)).1⟩
  let bR : Field × C(ℝ, ℝ) → Fin l → ℝ := fun w e => backReadout t ht d (x e) w
  have hbRm : Measurable bR :=
    measurable_pi_iff.mpr fun e => km4_measurable_backReadout t ht d (x e)
  let ν₀ : ProbabilityMeasure (Fin l → ℝ) := ⟨Q.map bR, inferInstance⟩
  have hμs : Tendsto μs atTop (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    change Tendsto (fun m => ∫ y, f y ∂L (subseq (idx m))) atTop (𝓝 (∫ y, f y ∂(Q.map bR)))
    rw [integral_map hbRm.aemeasurable f.continuous.aestronglyMeasurable]
    exact (hweak f).comp hidx_top
  let ge : C(Fin l → ℝ, ℝ) := ⟨fun y => y e, continuous_apply e⟩
  have hui : UniformlyIntegrableLaws μs ge := by
    refine uniformlyIntegrableLaws_of_moment_bound 2 one_lt_two C.toNNReal fun m => ?_
    refine le_of_eq_of_le (lintegral_congr fun y => ?_) ((hK₀ _ (hidx m)).2 e)
    change ENNReal.ofReal (|y e| ^ (2 : ℝ)) = ENNReal.ofReal (y e ^ 2)
    rw [Real.rpow_two, sq_abs]
  obtain ⟨hint, hintν, htend⟩ := tendsto_integral_of_tendsto_of_uniformlyIntegrableLaws hμs ge hui
  refine ⟨eventually_atTop.2 ⟨K₀, fun k hk => ?_⟩, ?_, ?_⟩
  · have h := hint ((k : ℕ) - K₀)
    change Integrable (fun y => y e) (L (subseq (idx ((k : ℕ) - K₀)))) at h
    rwa [hidx_back k hk] at h
  · exact (integrable_map_measure ge.continuous.aestronglyMeasurable hbRm.aemeasurable).1 hintν
  · have hlim : ∫ y, ge y ∂(ν₀ : Measure (Fin l → ℝ)) = ∫ w, backReadout t ht d (x e) w ∂Q :=
      integral_map hbRm.aemeasurable ge.continuous.aestronglyMeasurable
    rw [hlim] at htend
    refine (htend.comp hback).congr' (eventually_atTop.2 ⟨K₀, fun k hk => ?_⟩)
    change ∫ y, y e ∂L (subseq (idx ((k : ℕ) - K₀))) = _
    rw [hidx_back k hk]

end FPPFluctuations.Landscape.Lattice
