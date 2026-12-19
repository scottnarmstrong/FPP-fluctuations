module

public import FPPFluctuations.Landscape.Main.Lattice.Join.Mixture
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Brownian
public import FPPFluctuations.Landscape.Main.Lattice.Backvalue.Readout
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import FPPFluctuations.Landscape.Main.Lattice.Currentbm.Select
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Vector
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Average
import FPPFluctuations.Landscape.Main.Lattice.Currentgrid.Admissibility
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Increments of the backward value at drift zero are Brownian (landscape.tex, ls:1059–1060):
in any subsequential limit, the differences of the backward readouts from the start `0` have the
finite-dimensional laws of variance-two Brownian motion. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Tests of the increments of a joint one-cut vector from its first entry are tests of the
scaled one-cut increments under the weight law. -/
theorem km4_cb_integral_vector {l : ℕ} (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (n : ℕ+) (θ : Slope) (U : LatticeUnits) (r N : ℕ+) (q : ℝ) (i : Fin (l + 1) → ℤ) (j₀ : ℤ)
    (hq : ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) (f : (Fin l → ℝ) →ᵇ ℝ) :
    ∫ y, f (fun e => y e.succ - y 0) ∂((P.comap Subtype.val).map
        (km4CurrentVector n g θ U r N q i j₀)) =
      ∫ w, f (fun e => ((oneCutProfile r N q (i e.succ) w).toReal -
        (oneCutProfile r N q (i 0) w).toReal) / (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) ∂P := by
  obtain ⟨v, hv, hqv⟩ := hq
  have hl := km4_current_locus F P hU hP g hg v hv r N i
  dsimp only at hl
  rw [← hqv] at hl
  have hval : (P.comap (Subtype.val : km4CurrentLocus r N q i → Config 1)).map Subtype.val = P := by
    rw [map_comap_subtype_coe hl.1, Measure.restrict_eq_self_of_ae_mem hl.2]
  have hD : Continuous (fun y : Fin (l + 1) → ℝ => fun e : Fin l => y e.succ - y 0) :=
    continuous_pi fun e => (continuous_apply _).sub (continuous_apply _)
  have hZ : Measurable (fun w => fun e : Fin l => ((oneCutProfile r N q (i e.succ) w).toReal -
      (oneCutProfile r N q (i 0) w).toReal) / (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) :=
    measurable_pi_iff.mpr fun e =>
      (((km4_measurable_oneCutProfile _ _ _ _).ereal_toReal).sub
        ((km4_measurable_oneCutProfile _ _ _ _).ereal_toReal)).div_const _
  rw [integral_map (km4_current_vector_measurable n g θ U r N q i j₀).aemeasurable
    (f := fun y : Fin (l + 1) → ℝ => f (fun e => y e.succ - y 0))
    (f.continuous.comp hD).aestronglyMeasurable]
  conv_rhs => rw [← hval]
  rw [integral_map measurable_subtype_coe.aemeasurable
    (f := fun w : Config 1 => f (fun e => ((oneCutProfile r N q (i e.succ)
        w).toReal - (oneCutProfile r N q (i 0) w).toReal) /
        (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))))
    (f.continuous.measurable.comp hZ).aestronglyMeasurable]
  congr 1
  funext w
  congr 1
  funext e
  simp only [km4CurrentVector]
  ring

/-- Increments of the zero-drift backward value are Brownian (ls:1059–1060): in any subsequential
limit, the differences of the backward readouts from the start `0` have the finite-dimensional
laws of variance-two Brownian motion. -/
theorem km4_current_increments (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hBM : Km4FlatBrownian P g ζ σ hσ c₀)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+) (hs : StrictMono subseq)
    (hl : Tendsto (fun k => latticeLaw P (subseq k) g (θ (subseq k))
      (latticeUnits g σ (θ (subseq k)) (hσ.2.1 _) (hg₂ _))) atTop (𝓝 μ))
    (t : ℝ) (ht : 0 < t) {l : ℕ} (x : Fin l → ℝ) :
    ((μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ,ℝ))).map
        (fun w e => backReadout t ht 0 (x e) w - backReadout t ht 0 0 w) =
      (Brownian.brownianLaw 2 0 : Measure C(ℝ,ℝ)).map (fun B e => B (x e)) := by
  classical
  let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
  let x' : Fin (l + 1) → ℝ := Fin.cons 0 x
  let Dm : (Fin (l + 1) → ℝ) → Fin l → ℝ := fun y e => y e.succ - y 0
  have hDm : Continuous Dm := continuous_pi fun e => (continuous_apply _).sub (continuous_apply _)
  -- the cut layers
  obtain ⟨hgrid, -, -⟩ := km4_current_grid ζ ⟨t, ht⟩
  let jj : ℕ+ → ℕ+ := fun n => ⟨max 1 (currentCutLayers n ⟨t, ht⟩), lt_max_of_lt_left one_pos⟩
  have hjj : ∀ᶠ n in atTop, (jj n : ℕ) = currentCutLayers n ⟨t, ht⟩ :=
    hgrid.mono fun n hn => max_eq_right hn.1
  -- the joint limit of the current vector at the starts `0, x`
  obtain ⟨d₁, hd₁, hvec⟩ := km4_current_vector_tendsto F P g ζ σ hσ hg₂ hU hP hg c₀ hc₀ hBM
  obtain ⟨-, hweak, -⟩ := hvec θ μ subseq hs hl t ht 0 (by rw [abs_zero]; exact hd₁.le) jj hjj x'
  let L := fun n => km4CurrentMixture P n g (θ n) (U (θ n)) ζ (jj n) 0 x'
  -- the Brownian limit of the increments of the mixture
  have hBMlim : ∀ f : (Fin l → ℝ) →ᵇ ℝ,
      Tendsto (fun n => ∫ y, f.compContinuous ⟨Dm, hDm⟩ y ∂L n) atTop
        (𝓝 (∫ B, f (fun e => B (x e)) ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)))) := by
    intro f
    set c := ∫ B, f (fun e => B (x e)) ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
    set f' : (Fin (l + 1) → ℝ) →ᵇ ℝ := f.compContinuous ⟨Dm, hDm⟩
    let k := fun n : ℕ+ => nearestPowerBase n
    let M := fun n : ℕ+ => respLayers ζ (k n)
    let s := fun n : ℕ+ => Finset.Ico (M n - 1) (2 * M n - (jj n : ℕ) - 1)
    let r := fun n : ℕ+ => layerLength (k n) (jj n)
    let a := fun n : ℕ+ => (U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let b := fun n : ℕ+ => (U (θ n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let q := fun n : ℕ+ => slopeTilt g (θ n) - 0 * b n / a n
    let i := fun (n : ℕ+) (e : Fin (l + 1)) => round (a n * x' e)
    let j₀ := fun n : ℕ+ => round ((θ n : ℝ) * ((r n : ℕ) : ℝ))
    let ν := fun (n : ℕ+) (m : ℕ) => (P.comap Subtype.val).map (km4CurrentVector n g (θ n)
      (U (θ n)) (r n) (layerLength (k n) m.succPNat) (q n) (i n) (j₀ n))
    have hLdef (n : ℕ+) : L n = ((s n).card : ℝ≥0∞)⁻¹ • ∑ m ∈ s n, ν n m := rfl
    have hq0 (n : ℕ+) : q n = slopeTilt g (θ n) := by
      simp only [q, zero_mul, zero_div, sub_zero]
    obtain ⟨d₂, hd₂, hwin⟩ := km4_current_tilt_window F P hU hP g hg ζ σ hσ hg₂ c₀ hc₀
    have hqv : ∀ᶠ n in atTop, ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q n = deriv (slopeCost g.1) v :=
      (hwin θ 0 (by rw [abs_zero]; exact hd₂.le)).mono fun n hn => hn.2
    have hJ : ∀ᶠ n in atTop, 0 < (jj n : ℕ) ∧ (jj n : ℕ) < M n ∧
        ∀ m ∈ Finset.Ico (M n) (2 * M n - (jj n : ℕ)),
          admissibleLayers ζ (k n) (m + (jj n : ℕ)) := by
      filter_upwards [hgrid, hjj] with n hn hjn
      rw [hjn]
      exact ⟨hn.1, hn.2.1, fun m hm => (hn.2.2 m hm).2⟩
    have hne : ∀ᶠ n in atTop, (s n).Nonempty := hJ.mono fun n hn => by
      simp only [s, Finset.nonempty_Ico]
      omega
    -- the farthest continuation length
    have hsel (n : ℕ+) : ∃ m : ℕ, (s n).Nonempty → m ∈ s n ∧
        ∀ m' ∈ s n, |∫ y, f' y ∂ν n m' - c| ≤ |∫ y, f' y ∂ν n m - c| := by
      by_cases h : (s n).Nonempty
      · obtain ⟨m, hm, hmax⟩ :=
          Finset.exists_max_image (s n) (fun m => |∫ y, f' y ∂ν n m - c|) h
        exact ⟨m, fun _ => ⟨hm, hmax⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose ms hms using hsel
    let mm : ℕ+ → ℕ+ := fun n => (ms n).succPNat
    have hadm : ∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (mm n + jj n) := by
      filter_upwards [hJ, hne] with n hn hnen
      have hm := (hms n hnen).1
      simp only [s, Finset.mem_Ico] at hm
      have h := hn.2.2 ((ms n).succPNat) (by
        simp only [Finset.mem_Ico, Nat.succPNat_coe]
        omega)
      simpa only [mm, PNat.add_coe] using h
    let Zs := fun (n : ℕ+) (w : Config 1) (e : Fin l) =>
      ((oneCutProfile (r n) (layerLength (k n) (mm n)) (slopeTilt g (θ n))
          (round (a n * x e)) w).toReal -
        (oneCutProfile (r n) (layerLength (k n) (mm n)) (slopeTilt g (θ n)) 0 w).toReal) / b n
    have hlim : Tendsto (fun n => ∫ w, f (Zs n w) ∂P) atTop (𝓝 c) :=
      km4_cb_select_tendsto F P g ζ σ hσ hg₂ hU hP hg c₀ hc₀ hBM θ jj mm hadm x f
    have hident : ∀ᶠ n in atTop, ∫ y, f' y ∂ν n (ms n) = ∫ w, f (Zs n w) ∂P := by
      filter_upwards [hqv] with n hn
      have h := km4_cb_integral_vector F P hU hP g hg n (θ n) (U (θ n)) (r n)
        (layerLength (k n) (ms n).succPNat) (q n) (i n) (j₀ n) hn f
      calc
        ∫ y, f' y ∂ν n (ms n) = ∫ y, f (fun e => y e.succ - y 0) ∂ν n (ms n) :=
          integral_congr_ae (ae_of_all _ fun y => by
            simp only [f', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
              Dm])
        _ = _ := h
        _ = _ := by
          rw [hq0]
          simp only [Zs, mm, b, i, x', Fin.cons_succ, Fin.cons_zero, mul_zero, round_zero]
    have hbound : ∀ᶠ n in atTop, |∫ y, f' y ∂L n - c| ≤ |∫ y, f' y ∂ν n (ms n) - c| := by
      filter_upwards [hne, hqv] with n hn hqn
      rw [hLdef n, km4_integral_avg_measure (s n) (ν n) (fun m _ =>
        km4_current_vector_law_isProbabilityMeasure F P hU hP g hg n (θ n) (U (θ n)) (r n) _
          (q n) (i n) (j₀ n) hqn) f']
      exact km4_abs_avg_sub_le (fun m => ∫ y, f' y ∂ν n m) c (hms n hn).1 (hms n hn).2
    have hsel' : Tendsto (fun n => ∫ y, f' y ∂ν n (ms n)) atTop (𝓝 c) :=
      hlim.congr' (hident.mono fun n hn => hn.symm)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (hbound.mono fun n hn => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hsel'))
    simpa only [Real.norm_eq_abs] using hn
  -- compare the two limits
  have hsub : Tendsto subseq atTop atTop := by
    let o := OrderIso.pnatIsoNat
    have ho := ((o.strictMono.comp hs).comp o.symm.strictMono).tendsto_atTop
    simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
      o.symm.tendsto_atTop.comp (ho.comp o.tendsto_atTop)
  let Q := (μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let G : Field × C(ℝ, ℝ) → Fin l → ℝ :=
    fun w e => backReadout t ht 0 (x e) w - backReadout t ht 0 0 w
  have hG : Measurable G := measurable_pi_iff.mpr fun e =>
    (km4_measurable_backReadout t ht 0 (x e)).sub (km4_measurable_backReadout t ht 0 0)
  let Ψ : C(ℝ, ℝ) → Fin l → ℝ := fun B e => B (x e)
  have hΨ : Continuous Ψ := continuous_pi fun e => continuous_eval_const (x e)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hG.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hΨ.aemeasurable f.continuous.aestronglyMeasurable]
  have h1 := hweak (f.compContinuous ⟨Dm, hDm⟩)
  have hpt : (fun w => f.compContinuous ⟨Dm, hDm⟩ (fun e => backReadout t ht 0 (x' e) w)) =
      fun w => f (G w) := by
    funext w
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Dm, G,
      x', Fin.cons_succ, Fin.cons_zero]
  rw [hpt] at h1
  exact tendsto_nhds_unique h1 ((hBMlim f).comp hsub)

end FPPFluctuations.Landscape.Lattice
