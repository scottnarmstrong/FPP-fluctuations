module

public import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Functional
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Brownian
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import CurvatureVariance.Infra.FPP.Translation
import CurvatureVariance.Infra.FPP.Model
import FPPFluctuations.Landscape.Main.Lattice.Currentline.Independence
import FPPFluctuations.Landscape.Main.Lattice.Currentline.Replacement
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Lattice.CorChart.PassageTime
import KPZDirectedLandscape.FieldProbability.Moving.Mapping
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The passage to the limit on a fixed window (landscape.tex, lines 1046–1050): for a fixed
choice of continuation lengths, the truncated one-cut minima built from the strip lines and the
flat factor converge in law to the truncated backward minima of the limit field and an
independent variance-two Brownian motion. The strip lines are replaced by rows of the lattice
field, which is decoupled from the independent flat factor. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate measurable_translate)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

/-- The flat factor of the continuation after the first `r` columns. -/
theorem km4_measurable_flatInput (N : ℕ+) (q : ℝ) (j₀ : ℤ) (a b : Ioi (0 : ℝ)) (r : ℕ) :
    Measurable (fun w : Config 1 => km4FlatFactor N q j₀ a b
      (fun i j => stripCost 0 (N : ℕ) (translate (vtx r 0) w) i j)) := by
  refine (km4_measurable_flatFactor N q j₀ a b).comp ?_
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have h : Measurable (fun w : Config 1 => stripCost 0 (N : ℕ) w i j) := measurable_corTimeIn _ _ _
  exact h.comp (measurable_translate _)

/-- The law of the flat factor of the continuation is the anchored flat-path law. -/
theorem km4_map_flatInput (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (v : ℝ) (hv : |v| ≤ 5 / 4) (N : ℕ+) (q : ℝ) (hq : q = deriv (slopeCost g.1) v)
    (j₀ : ℤ) (a b : Ioi (0 : ℝ)) (r : ℕ) :
    P.map (fun w : Config 1 => km4FlatFactor N q j₀ a b
      (fun i j => stripCost 0 (N : ℕ) (translate (vtx r 0) w) i j)) =
      (P.comap Subtype.val).map (anchoredFlatPath N q j₀ a b) := by
  subst hq
  obtain ⟨hL, hfull, -, -⟩ := km4_flat_profile_domain F P hU hP g hg v hv N
  let G := fun w : Config 1 => km4FlatFactor N (deriv (slopeCost g.1) v) j₀ a b
    (fun i j => stripCost 0 (N : ℕ) w i j)
  have hG : Measurable G := by
    refine (km4_measurable_flatFactor N _ j₀ a b).comp ?_
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    exact (measurable_corTimeIn _ _ _ : Measurable (fun w : Config 1 => stripCost 0 (N : ℕ) w i j))
  have hT : MeasurePreserving (translate (vtx r 0)) P P :=
    CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP _
  change P.map (G ∘ translate (vtx r 0)) = _
  rw [← Measure.map_map hG hT.measurable, hT.map_eq]
  have hval : (P.comap (Subtype.val : flatProfileLocus N (deriv (slopeCost g.1) v) → Config 1)).map
      Subtype.val = P := by
    rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
  conv_lhs => rw [← hval]
  rw [Measure.map_map hG measurable_subtype_coe]
  rfl

/-- Pushing a product forward through a function of the two coordinates. -/
theorem km4_map_prod_comp {Ω Ω' α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {f : Ω → α} {g : Ω' → β} (hf : Measurable f) (hg : Measurable g)
    {H : α × β → γ} (hH : Measurable H) :
    (P.prod P').map (fun ω => H (f ω.1, g ω.2)) = ((P.map f).prod (P'.map g)).map H := by
  rw [Measure.map_prod_map P P' hf hg, Measure.map_map hH (hf.prodMap hg)]
  rfl

/-- Independent coordinates may be read from two independent copies. -/
theorem km4_map_indep_comp {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g P)
    {H : α × β → γ} (hH : Measurable H) :
    P.map (fun w => H (f w, g w)) = (P.prod P).map (fun ω => H (f ω.1, g ω.2)) := by
  rw [km4_map_prod_comp P P hf hg hH,
    ← (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind,
    Measure.map_map hH (hf.prodMk hg)]
  rfl

private theorem trunc_tendsto_div {a c : ℕ+ → ℝ} (ha : Tendsto a atTop atTop)
    (hc : ∀ n, |c n| ≤ 1) : Tendsto (fun n => c n / a n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ha.inv_tendsto_atTop
  filter_upwards [ha.eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hn.le) (hc n)

private theorem trunc_tendsto_subseq {subseq : ℕ+ → ℕ+} (hs : StrictMono subseq) :
    Tendsto subseq atTop atTop := by
  let o := OrderIso.pnatIsoNat
  have ho := ((o.strictMono.comp hs).comp o.symm.strictMono).tendsto_atTop
  simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
    o.symm.tendsto_atTop.comp (ho.comp o.tendsto_atTop)

/-- Truncated convergence for a fixed choice of continuation lengths `m`. -/
theorem km4_current_trunc_tendsto (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (c₀ : ℝ) (hBM : Km4FlatBrownian P g ζ σ hσ c₀)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+) (hs : StrictMono subseq)
    (t : ℝ) (ht : 0 < t) (d Y : ℝ) (hY : 0 ≤ Y)
    (r m : ℕ+ → ℕ+) (hr : ∀ n, 2 ≤ (r n : ℕ)) {l : ℕ} (x : Fin l → ℝ) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    let a := fun n : ℕ+ => (U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let b := fun n : ℕ+ => (U (θ n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let q := fun n : ℕ+ => slopeTilt g (θ n) - d * b n / a n
    let j₀ := fun n : ℕ+ => round ((θ n : ℝ) * ((r n : ℕ) : ℝ))
    let i := fun (n : ℕ+) (e : Fin l) => round (a n * x e)
    let Φ := fun (n : ℕ+) (w : Config 1) (e : Fin l) => clTrunc Y d
      (km4StripLine n g (θ n) (U (θ n)) (r n) (hr n) (i n e) w)
      (km4FlatFactor (layerLength (nearestPowerBase n) (m n)) (q n) (j₀ n)
        ⟨a n, mul_pos (U (θ n)).transverse_pos (by positivity)⟩
        ⟨b n, mul_pos (U (θ n)).height_pos (by positivity)⟩
        (fun i j => stripCost 0 (layerLength (nearestPowerBase n) (m n) : ℕ)
          (translate (vtx (r n : ℕ) 0) w) i j))
      (((j₀ n : ℝ) - (θ n : ℝ) * ((r n : ℕ) : ℝ)) / a n) ((i n e : ℝ) / a n)
    let Ψ := fun (w : Field × C(ℝ, ℝ)) (e : Fin l) =>
      clTrunc Y d (clRow w.1 ⟨t, ht⟩ (x e)) w.2 0 (x e)
    Tendsto (fun k => latticeLaw P (subseq k) g (θ (subseq k)) (U (θ (subseq k)))) atTop
      (𝓝 μ) →
    Tendsto (fun n : ℕ+ => ((r n : ℕ) : ℝ) / (n : ℕ)) atTop (𝓝 t) →
    (∀ᶠ n in atTop, admissibleLayers ζ (nearestPowerBase n) (m n) ∧
      |q n - slopeTilt g (θ n)| ≤
        c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3) ∧
      ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q n = deriv (slopeCost g.1) v) →
    (∀ n, Measurable (Φ n)) ∧ Measurable Ψ ∧
      ∀ f : (Fin l → ℝ) →ᵇ ℝ, Tendsto (fun k => ∫ w, f (Φ (subseq k) w) ∂P) atTop
        (𝓝 (∫ w, f (Ψ w) ∂(μ : Measure Field).prod
          (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)))) := by
  intro U a b q j₀ i Φ Ψ hl hrt hm
  let : PolishSpace Field := polishSpace_continuousMap_real R4up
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
  have hsub := trunc_tendsto_subseq hs
  -- parameters of the readout
  let s : ℕ+ → Ioi (0 : ℝ) := fun n =>
    ⟨((r n : ℕ) : ℝ) / (n : ℕ), div_pos (Nat.cast_pos.mpr (r n).2) (hpos n)⟩
  let o : ℕ+ → ℝ := fun n => ((j₀ n : ℝ) - (θ n : ℝ) * ((r n : ℕ) : ℝ)) / a n
  let xs : ℕ+ → Fin l → ℝ := fun n e => (i n e : ℝ) / a n
  let π : ℕ+ → Ioi (0 : ℝ) × ℝ × (Fin l → ℝ) := fun n => (s n, o n, xs n)
  let π₀ : Ioi (0 : ℝ) × ℝ × (Fin l → ℝ) := (⟨t, ht⟩, 0, x)
  have hπ : Tendsto π atTop (𝓝 π₀) := by
    refine (tendsto_subtype_rng.mpr hrt).prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · refine trunc_tendsto_div ha_top fun n => ?_
      have h := abs_sub_round ((θ n : ℝ) * ((r n : ℕ) : ℝ))
      rw [abs_sub_comm] at h
      linarith
    · refine tendsto_pi_nhds.mpr fun e => ?_
      have h := trunc_tendsto_div (c := fun n => (i n e : ℝ) - a n * x e) ha_top fun n => by
        have h := abs_sub_round (a n * x e)
        rw [abs_sub_comm] at h
        dsimp only [i]
        linarith
      have he : (fun n => ((i n e : ℝ) - a n * x e) / a n) = fun n => xs n e - x e := by
        funext n
        dsimp only [xs]
        field_simp [(ha_pos n).ne']
      rw [he] at h
      simpa only [sub_add_cancel, zero_add] using h.add_const (x e)
  -- the continuous readouts
  let Gf : (Ioi (0 : ℝ) × ℝ × (Fin l → ℝ)) × (Field × C(ℝ, ℝ)) → Fin l → ℝ :=
    fun p e => clTrunc Y d (clRow p.2.1 p.1.1 (p.1.2.2 e)) p.2.2 p.1.2.1 (p.1.2.2 e)
  have hGf : Continuous Gf := by
    refine continuous_pi fun e => ?_
    have hrow : Continuous (fun p : (Ioi (0 : ℝ) × ℝ × (Fin l → ℝ)) × (Field × C(ℝ, ℝ)) =>
        clRow p.2.1 p.1.1 (p.1.2.2 e)) :=
      km4_continuous_clRow.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_apply e).comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
    have hin : Continuous (fun p : (Ioi (0 : ℝ) × ℝ × (Fin l → ℝ)) × (Field × C(ℝ, ℝ)) =>
        (clRow p.2.1 p.1.1 (p.1.2.2 e), p.2.2, p.1.2.1, p.1.2.2 e)) :=
      hrow.prodMk (by fun_prop)
    exact (km4_continuous_clTrunc Y d).comp hin
  have hΨ : Continuous Ψ := hGf.comp (Continuous.prodMk_right π₀)
  let H : ℕ+ → (Fin l → C(ℝ, ℝ)) × C(ℝ, ℝ) → Fin l → ℝ :=
    fun n p e => clTrunc Y d (p.1 e) p.2 (o n) (xs n e)
  have hH (n : ℕ+) : Continuous (H n) := by
    refine continuous_pi fun e => ?_
    have hin : Continuous (fun p : (Fin l → C(ℝ, ℝ)) × C(ℝ, ℝ) =>
        (p.1 e, p.2, o n, xs n e)) :=
      ((continuous_apply e).comp continuous_fst).prodMk (by fun_prop)
    exact (km4_continuous_clTrunc Y d).comp hin
  let N : ℕ+ → ℕ+ := fun n => layerLength (nearestPowerBase n) (m n)
  let aI : ℕ+ → Ioi (0 : ℝ) := fun n => ⟨a n, ha_pos n⟩
  let bI : ℕ+ → Ioi (0 : ℝ) := fun n => ⟨b n, hb_pos n⟩
  let S : ℕ+ → Config 1 → Fin l → C(ℝ, ℝ) :=
    fun n w e => km4StripLine n g (θ n) (U (θ n)) (r n) (hr n) (i n e) w
  let X : ℕ+ → Config 1 → C(ℝ, ℝ) := fun n w => km4FlatFactor (N n) (q n) (j₀ n) (aI n) (bI n)
    (fun i j => stripCost 0 (N n : ℕ) (translate (vtx (r n : ℕ) 0) w) i j)
  have hX (n : ℕ+) : Measurable (X n) :=
    km4_measurable_flatInput (N n) (q n) (j₀ n) (aI n) (bI n) (r n)
  have hind (n : ℕ+) := km4_current_line_indep F P hP n g (θ n) (U (θ n)) (r n) (hr n) (N n)
    (q n) (j₀ n) (aI n) (bI n) (i n)
  have hΦH (n : ℕ+) : Φ n = fun w => H n (S n w, X n w) := rfl
  have hΦ (n : ℕ+) : Measurable (Φ n) := by
    rw [hΦH]
    exact (hH n).measurable.comp ((hind n).1.prodMk (hX n))
  refine ⟨hΦ, hΨ.measurable, fun f => ?_⟩
  -- the flat factors converge to Brownian motion
  have hBM' := hBM hg₂ θ m q j₀ (hm.mono fun n h => ⟨h.1, h.2.1⟩)
  obtain ⟨laws, hlaws_eq, hlaws⟩ := hBM'
  let LX : ℕ+ → ProbabilityMeasure C(ℝ, ℝ) := fun n =>
    ProbabilityMeasure.map ⟨P, inferInstance⟩ (X n)
  have hLX : Tendsto (fun k => LX (subseq k)) atTop (𝓝 (Brownian.brownianLaw 2 0)) := by
    refine Tendsto.comp (g := LX) (hlaws.congr' ?_) hsub
    filter_upwards [hlaws_eq, hm] with n hn hmn
    obtain ⟨v, hv, hqv⟩ := hmn.2.2
    apply ProbabilityMeasure.toMeasure_injective
    rw [hn]
    exact (km4_map_flatInput F P hU hP g hg v hv (N n) (q n) hqv (j₀ n) (aI n) (bI n)
      (r n)).symm
  let LF : ℕ+ → FieldLaw := fun n => latticeLaw P n g (θ n) (U (θ n))
  have hprod : Tendsto (fun k => (LF (subseq k)).prod (LX (subseq k))) atTop
      (𝓝 (μ.prod (Brownian.brownianLaw 2 0))) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hl.prodMk_nhds hLX)
  -- the field-row readouts converge in law
  let ord := OrderIso.pnatIsoNat.symm
  let aC : ℕ → C(Field × C(ℝ, ℝ), Fin l → ℝ) := fun k =>
    ⟨fun w => Gf (π (subseq (ord k)), w), hGf.comp (Continuous.prodMk_right _)⟩
  let bC : C(Field × C(ℝ, ℝ), Fin l → ℝ) := ⟨Ψ, hΨ⟩
  have hmap := tendsto_map_of_locallyUniformly_tendsto (hprod.comp ord.tendsto_atTop) aC bC
    fun K hK => km4_tendstoUniformlyOn_of_continuous hGf
      (hπ.comp (hsub.comp ord.tendsto_atTop)) hK
  let A : ℕ+ → Config 1 × Config 1 → Fin l → ℝ := fun k w =>
    Gf (π (subseq k), (latticeField (subseq k) g (θ (subseq k)) (U (θ (subseq k))) w.1,
      X (subseq k) w.2))
  let B : ℕ+ → Config 1 × Config 1 → Fin l → ℝ := fun k w =>
    H (subseq k) (S (subseq k) w.1, X (subseq k) w.2)
  let Q := (μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  have hfield (n : ℕ+) := km4_compose_measurable_field n g (θ n) (U (θ n))
  have hA (k : ℕ+) : Measurable (A k) :=
    hGf.measurable.comp (measurable_const.prodMk
      (((hfield _).comp measurable_fst).prodMk ((hX _).comp measurable_snd)))
  have hB (k : ℕ+) : Measurable (B k) :=
    (hH _).measurable.comp (((hind _).1.comp measurable_fst).prodMk ((hX _).comp measurable_snd))
  have hAZ : TendstoInDistribution A atTop Ψ (fun _ => P.prod P) Q := by
    refine ⟨fun k => (hA k).aemeasurable, hΨ.measurable.aemeasurable, ?_⟩
    rw [← ord.map_atTop]
    apply Filter.tendsto_map'_iff.mpr
    refine hmap.congr fun k => ProbabilityMeasure.toMeasure_injective ?_
    exact (km4_map_prod_comp P P (hfield _) (hX _) (aC k).continuous.measurable).symm
  -- the strip lines replace the field rows
  have hclose : TendstoInMeasure (P.prod P) (B - A) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    let bad : ℕ+ → Fin l → Set (Config 1) := fun n e => {w | ∃ y ∈ Icc (-Y) Y,
      ε / 2 < |km4StripLine n g (θ n) (U (θ n)) (r n) (hr n) (i n e) w y -
        fieldAt (latticeField n g (θ n) (U (θ n)) w) 0 (((r n : ℕ) : ℝ) / (n : ℕ))
          (by positivity) ((i n e : ℝ) / a n) y|}
    have hbad (e : Fin l) : Tendsto (fun k => P (bad (subseq k) e)) atTop (𝓝 0) := by
      have hrT : ∀ᶠ n : ℕ+ in atTop, t / 2 ≤ ((r n : ℕ) : ℝ) / (n : ℕ) ∧
          ((r n : ℕ) : ℝ) / (n : ℕ) ≤ 2 * t := by
        filter_upwards [hrt.eventually (lt_mem_nhds (by linarith : t / 2 < t)),
          hrt.eventually (gt_mem_nhds (by linarith : t < 2 * t))] with n h1 h2
        exact ⟨h1.le, h2.le⟩
      have hXb : ∀ᶠ n : ℕ+ in atTop, |(i n e : ℝ) / a n| ≤ |x e| + 1 := by
        filter_upwards [ha_top.eventually_ge_atTop 1] with n hn
        have h := abs_sub_round (a n * x e)
        have hpos := ha_pos n
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        have h2 : |(i n e : ℝ)| ≤ |a n * x e| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (i n e : ℝ) (a n * x e)
          rw [abs_sub_comm] at h
          dsimp only [i] at this ⊢
          linarith
        rw [abs_mul, abs_of_pos hpos] at h2
        nlinarith [abs_nonneg (x e)]
      exact (km4_stripLine_replacement F P g ζ σ hσ hg₂ θ hU hP hg r hr
        (fun n => i n e) Y (ε / 2) (half_pos hε) (t / 2) (2 * t) (half_pos ht) hrT
        (|x e| + 1) hXb).comp hsub
    have hsum : Tendsto (fun k => ∑ e, P (bad (subseq k) e)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun e _ => hbad e
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun k => ?_)
    calc
      _ ≤ (P.prod P) (⋃ e, bad (subseq k) e ×ˢ univ) := by
        apply measure_mono
        intro w hw
        apply mem_iUnion.mpr
        by_contra! hgood
        refine (not_lt_of_ge hw) ((dist_pi_lt_iff hε).mpr fun e => ?_)
        have hg' : ∀ y ∈ Icc (-Y) Y, |S (subseq k) w.1 e y -
            clRow (latticeField (subseq k) g (θ (subseq k)) (U (θ (subseq k))) w.1)
              (s (subseq k)) (xs (subseq k) e) y| ≤ ε / 2 := by
          intro y hy
          by_contra hlt
          exact hgood e ⟨⟨y, hy, lt_of_not_ge hlt⟩, mem_univ _⟩
        have hle := km4_abs_clTrunc_sub_le (d := d) hY _ _ (X (subseq k) w.2)
          (o (subseq k)) (xs (subseq k) e) hg'
        rw [Real.dist_eq]
        change |B k w e - A k w e - 0| < ε
        rw [sub_zero]
        exact hle.trans_lt (half_lt_self hε)
      _ ≤ ∑ e, (P.prod P) (bad (subseq k) e ×ˢ univ) := measure_iUnion_fintype_le _ _
      _ = _ := by simp only [Measure.prod_prod, measure_univ, mul_one]
  have hBZ := tendstoInDistribution_of_tendstoInMeasure_sub B Ψ hAZ hclose
    (fun k => (hB k).aemeasurable)
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hBZ.tendsto f
  refine hint.congr (fun k => ?_) |>.trans_eq ?_
  · change ∫ y, f y ∂((P.prod P).map (B k)) = _
    rw [← km4_map_indep_comp P ((hind _).1) (hX _) ((hind _).2) (hH _).measurable,
      integral_map ((hΦ _).aemeasurable) f.continuous.aestronglyMeasurable]
  · congr 1
    change ∫ y, f y ∂(Q.map Ψ) = _
    rw [integral_map hΨ.measurable.aemeasurable f.continuous.aestronglyMeasurable]

end FPPFluctuations.Landscape.Lattice
