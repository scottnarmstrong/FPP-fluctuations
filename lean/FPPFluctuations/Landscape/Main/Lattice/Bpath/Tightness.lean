module

public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import KPZDirectedLandscape.Brownian.Glue.Law
import KPZDirectedLandscape.FieldProbability.Evaluation.DenseBorel
import KPZDirectedLandscape.FieldProbability.Boxes.Coordinates
import KPZDirectedLandscape.FieldProbability.Tightness.Local
import FPPFluctuations.Landscape.Main.Lattice.Bpath.MinimumTests
import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import KPZDirectedLandscape.FieldProbability.Weak.Sequence
import KPZDirectedLandscape.FieldProbability.Means.Convergence
import KPZDirectedLandscape.FieldProbability.Means.Tails
import FPPFluctuations.Landscape.Main.Lattice.Mintest.Orthants
import Mathlib.Data.Finset.Sort

/-! Fourth and first increment moments from the flat-profile tails, and tightness
in the compact-open topology (ls:885). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

/-- The pushforward defining the anchored law is measurable in the compact-open Borel structure. -/
theorem km4_bpath_measurable_anchored (N : ℕ+) (q : ℝ) (j : ℤ)
    (a b : Ioi (0 : ℝ)) : Measurable (anchoredFlatPath N q j a b) := by
  obtain ⟨D, _, _, _, hD⟩ :=
    FieldProbability.exists_countable_dense_field_eval_generators (X := ℝ) dense_univ
  change @Measurable _ _ _ (borel C(ℝ, ℝ)) _
  rw [hD, measurable_comap_iff]
  apply measurable_pi_iff.mpr
  intro t
  exact (((ContinuousMap.measurable_eval _).comp (km4_measurable_flatProfilePath N q)).sub
    ((ContinuousMap.measurable_eval _).comp (km4_measurable_flatProfilePath N q))).div_const _

/-- A common fourth increment moment bound for a sequence pinned at zero gives tightness. -/
theorem km4_bpath_tight_of_fourth_moment (μ : ℕ → ProbabilityMeasure C(ℝ, ℝ))
    (M : ℝ≥0) (hM : ∀ᶠ n in atTop,
      (∀ᵐ f ∂(μ n : Measure C(ℝ, ℝ)), f 0 = 0) ∧
      ∀ x y : ℝ, (∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (4 : ℝ)) ∂(μ n : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal ((M : ℝ) * dist x y ^ (2 : ℝ))) :
    IsTightMeasureSet (range fun n => (μ n : Measure C(ℝ, ℝ))) := by
  apply FieldProbability.isTightMeasureSet_of_local_increment_moments (d := 1)
    (by decide) (fun x _ => x) FieldProbability.isometry_realOneCoordinate
    μ 4 2 (by norm_num) (by norm_num)
  intro K _ hK
  obtain ⟨o, ho⟩ := hK
  refine ⟨⟨o, ho⟩, max M (M * Real.toNNReal (dist o 0 ^ (2 : ℝ))), ?_⟩
  filter_upwards [hM] with n hn
  refine ⟨?_, fun x y => (hn.2 x y).trans ?_⟩
  · have he : (fun f : C(ℝ, ℝ) => ENNReal.ofReal (|f o| ^ (4 : ℝ))) =ᵐ[(μ n : Measure _)]
        fun f => ENNReal.ofReal (dist (f o) (f 0) ^ (4 : ℝ)) := by
      filter_upwards [hn.1] with f hf
      rw [hf, Real.dist_eq, sub_zero]
    rw [lintegral_congr_ae he]
    refine (hn.2 o 0).trans ?_
    have hh := le_max_right M (M * Real.toNNReal (dist o 0 ^ (2 : ℝ)))
    calc
      _ = ((M * Real.toNNReal (dist o 0 ^ (2 : ℝ)) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, ENNReal.ofReal_mul M.coe_nonneg]
        rw [show ENNReal.ofReal (M : ℝ) = M from ENNReal.ofReal_eq_coe_nnreal M.coe_nonneg]
        rfl
      _ ≤ _ := ENNReal.coe_le_coe.mpr hh
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_left M
      (M * Real.toNNReal (dist o 0 ^ (2 : ℝ))))) (by positivity)

/-- The probability law of the physically normalized profile on its full-measure locus. -/
@[expose] noncomputable def km4BpathLaw (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℕ+) (q : ℝ) (j : ℤ) (a b : Ioi (0 : ℝ))
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q) : ProbabilityMeasure C(ℝ, ℝ) := by
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  have hm := km4_measurableSet_flatProfileLocus N q
  have hQ : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe hm, Measure.restrict_eq_self_of_ae_mem hfull]
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 (hQ ▸ ‹IsProbabilityMeasure P›)
  exact ProbabilityMeasure.map (⟨Q, inferInstance⟩ : ProbabilityMeasure (flatProfileLocus N q))
    (anchoredFlatPath N q j a b)

theorem km4_bpath_toMeasure_law (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℕ+) (q : ℝ) (j : ℤ) (a b : Ioi (0 : ℝ))
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q) :
    (km4BpathLaw P N q j a b hfull : Measure C(ℝ, ℝ)) =
      (P.comap Subtype.val).map (anchoredFlatPath N q j a b) := rfl

theorem km4_bpath_law_pinned (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℕ+) (q : ℝ) (j : ℤ) (a b : Ioi (0 : ℝ))
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q) :
    ∀ᵐ f ∂(km4BpathLaw P N q j a b hfull : Measure C(ℝ, ℝ)), f 0 = 0 := by
  rw [km4_bpath_toMeasure_law, ae_map_iff (km4_bpath_measurable_anchored N q j a b).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
  exact Eventually.of_forall fun w => by simp [anchoredFlatPath]

/-- Passing the unnormalized profile moments through the physical change of units. -/
theorem km4_bpath_law_increment_moment (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℕ+) (q : ℝ) (j : ℤ) (a b : Ioi (0 : ℝ))
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q)
    (p : ℝ) (hp : 0 ≤ p) (M : ℝ≥0)
    (hraw : ∀ x y : ℝ,
      (∫⁻ w, ENNReal.ofReal (|flatProfilePath N q w x - flatProfilePath N q w y| ^ p)
        ∂P.comap Subtype.val) ≤ (M : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt |x - y|) ^ p))
    (x y : ℝ) :
    (∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ p) ∂(km4BpathLaw P N q j a b hfull : Measure C(ℝ, ℝ))) ≤
      ENNReal.ofReal ((M : ℝ) * (Real.sqrt a / b : ℝ) ^ p * dist x y ^ (p / 2)) := by
  rw [km4_bpath_toMeasure_law, lintegral_map (by fun_prop) (km4_bpath_measurable_anchored N q j a b)]
  let X := (j : ℝ) + (a : ℝ) * x
  let Y := (j : ℝ) + (a : ℝ) * y
  have he (w : flatProfileLocus N q) :
      dist (anchoredFlatPath N q j a b w x) (anchoredFlatPath N q j a b w y) =
        |flatProfilePath N q w X - flatProfilePath N q w Y| * (b : ℝ)⁻¹ := by
    rw [Real.dist_eq]
    change |(flatProfilePath N q w X - flatProfilePath N q w j) / (b : ℝ) -
        (flatProfilePath N q w Y - flatProfilePath N q w j) / (b : ℝ)| = _
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos b.2, div_eq_mul_inv]
  simp_rw [he, Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr b.2.le),
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm _ (ENNReal.ofReal ((b : ℝ)⁻¹ ^ p))]
  have hm : Measurable (fun w : flatProfileLocus N q =>
      ENNReal.ofReal (|flatProfilePath N q w X - flatProfilePath N q w Y| ^ p)) := by
    simp only [← Real.dist_eq]
    refine ((Real.continuous_rpow_const hp).measurable.comp ?_).ennreal_ofReal
    exact ((ContinuousMap.measurable_eval X).comp (km4_measurable_flatProfilePath N q)).dist
      ((ContinuousMap.measurable_eval Y).comp (km4_measurable_flatProfilePath N q))
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_of_nonneg_left (hraw X Y) (by positivity)).trans_eq ?_
  have hXY : |X - Y| = (a : ℝ) * dist x y := by
    rw [Real.dist_eq, show X - Y = (a : ℝ) * (x - y) by dsimp [X, Y]; ring,
      abs_mul, abs_of_pos a.2]
  rw [hXY, Real.sqrt_mul a.2.le, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    ← (show ENNReal.ofReal (M : ℝ) = M from ENNReal.ofReal_eq_coe_nnreal M.coe_nonneg), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr b.2.le) _)]
  congr 1
  rw [Real.sqrt_eq_rpow (x := dist x y), ← Real.rpow_mul (dist_nonneg : 0 ≤ dist x y)]
  simp only [div_eq_mul_inv, Real.mul_rpow (Real.sqrt_nonneg _) (inv_nonneg.mpr b.2.le)]
  rw [show (1 : ℝ) * 2⁻¹ * p = p * 2⁻¹ by ring]
  ring

private theorem bpath_price_second {m : ℕ} [Nonempty (Fin m)]
    (μ : ℕ → ProbabilityMeasure C(ℝ, ℝ)) (x c : Fin m → ℝ)
    (h : ∀ i, ∃ M : ℝ≥0, ∀ n,
      (∫⁻ f, ENNReal.ofReal (|f (x i)| ^ (2 : ℝ)) ∂(μ n : Measure C(ℝ, ℝ))) ≤ M) :
    ∃ B : ℝ≥0, ∀ n, (∫⁻ f, ENNReal.ofReal (|(km4BpathPrice c) (fun i => f (x i))| ^ (2 : ℝ))
      ∂(μ n : Measure C(ℝ, ℝ))) ≤ B := by
  choose M hM using h
  let B : ℝ≥0 := ∑ i, 2 * (Real.toNNReal (c i ^ 2) + M i)
  refine ⟨B, fun n => ?_⟩
  calc
    _ ≤ ∫⁻ f, ∑ i, (2 : ℝ≥0∞) * (ENNReal.ofReal (c i ^ 2) + ENNReal.ofReal (|f (x i)| ^ (2 : ℝ)))
        ∂(μ n : Measure C(ℝ, ℝ)) := by
      apply lintegral_mono
      intro f
      obtain ⟨i, hi⟩ := Finite.exists_min (fun i => c i + f (x i))
      have he : (km4BpathPrice c) (fun i => f (x i)) = c i + f (x i) :=
        le_antisymm (ciInf_le (Finite.bddBelow_range _) i) (le_ciInf hi)
      dsimp only
      rw [he, Real.rpow_two, sq_abs]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
      rw [← ENNReal.ofReal_add (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_two, sq_abs]
      nlinarith only [sq_nonneg (c i - f (x i))]
    _ ≤ B := by
      rw [lintegral_finsetSum]
      · simp only [B, ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_ofNat]
        apply Finset.sum_le_sum
        intro i _
        have hm : Measurable (fun f : C(ℝ, ℝ) => ENNReal.ofReal (|f (x i)| ^ (2 : ℝ))) := by
          simp only [Real.rpow_two, sq_abs]
          exact ((ContinuousMap.measurable_eval (x i)).pow_const 2).ennreal_ofReal
        change (∫⁻ f : C(ℝ, ℝ), 2 * ((fun _ : C(ℝ, ℝ) => ENNReal.ofReal (c i ^ 2)) +
          fun f : C(ℝ, ℝ) => ENNReal.ofReal (|f (x i)| ^ (2 : ℝ))) f ∂(μ n : Measure C(ℝ, ℝ))) ≤ _
        rw [lintegral_const_mul _ (measurable_const.add hm)]
        simp only [Pi.add_apply]
        rw [lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
        rw [show ENNReal.ofReal (c i ^ 2) = (Real.toNNReal (c i ^ 2) : ℝ≥0∞) from rfl]
        gcongr
        exact hM i n
      · intro i _
        simp only [Real.rpow_two, sq_abs]
        exact (measurable_const.add (((ContinuousMap.measurable_eval (x i)).pow_const 2).ennreal_ofReal)).const_mul _

/-- On a vector pinned at one index, a capped test is an uncapped price test. -/
private theorem bpath_cap_eq_price {m : ℕ} [Nonempty (Fin m)] (i₀ : Fin m)
    (u : ℝ) (c y : Fin m → ℝ) (hy : y i₀ = 0) :
    km4BpathMinimum u c y =
      km4BpathPrice (fun i => if i = i₀ then min u (-c i₀) else -c i) y := by
  classical
  change Finset.univ.inf' Finset.univ_nonempty (fun i : Option (Fin m) => i.elim u (fun i => y i - c i)) = _
  rw [km4_bpath_inf_univ]
  apply le_antisymm
  · apply le_ciInf
    intro i
    by_cases h : i = i₀
    · subst i
      simp only [ite_eq_left, hy, add_zero]
      exact le_min (ciInf_le (Finite.bddBelow_range _) none)
        (by simpa only [Option.elim_some, hy, zero_sub] using
          (ciInf_le (Finite.bddBelow_range
            (fun i : Option (Fin m) => i.elim u (fun i => y i - c i))) (some i₀)))
    · simpa only [ite_eq_right h, sub_eq_neg_add, Option.elim_some] using
        (ciInf_le (Finite.bddBelow_range
          (fun i : Option (Fin m) => i.elim u (fun i => y i - c i))) (some i))
  · apply le_ciInf
    intro i
    let d (j : Fin m) := (if j = i₀ then min u (-c i₀) else -c j) + y j
    change (⨅ j, d j) ≤ _
    cases i with
    | none =>
      exact (ciInf_le (Finite.bddBelow_range _) i₀).trans (by simp [d, hy])
    | some i =>
      refine (ciInf_le (Finite.bddBelow_range _) i).trans ?_
      by_cases h : i = i₀
      · subst i
        simp [d, hy]
      · simp [d, h, sub_eq_neg_add]

/-- Tightness and convergence of the uncapped price tests on sorted grids including
zero determine the path law. -/
theorem km4_bpath_tendsto_of_price_tests (μ : ℕ → ProbabilityMeasure C(ℝ, ℝ))
    (htight : IsTightMeasureSet (range fun n => (μ n : Measure C(ℝ, ℝ))))
    (hpin : ∀ n, ∀ᵐ f ∂(μ n : Measure C(ℝ, ℝ)), f 0 = 0)
    (hmoment : ∀ x : ℝ, ∃ M : ℝ≥0, ∀ n,
      (∫⁻ f, ENNReal.ofReal (|f x| ^ (2 : ℝ)) ∂(μ n : Measure C(ℝ, ℝ))) ≤ M)
    (hprice : ∀ (m : ℕ) [Nonempty (Fin m)] (x : Fin m → ℝ), StrictMono x →
      ∀ c : Fin m → ℝ, Tendsto (fun n => ∫ f : C(ℝ, ℝ), ⨅ i, c i + f (x i) ∂(μ n : Measure C(ℝ, ℝ)))
        atTop (𝓝 (∫ f : C(ℝ, ℝ), ⨅ i, c i + f (x i)
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))))) :
    Tendsto μ atTop (𝓝 (Brownian.brownianLaw 2 0)) := by
  classical
  let W := Brownian.brownianLaw 2 0
  let : PolishSpace C(ℝ, ℝ) := FieldProbability.polishSpace_continuousMap_real ℝ
  apply FieldProbability.tendsto_of_tight_of_subseq_eq htight
  intro η k hk hη
  have hpinned : ∀ᵐ f ∂(η : Measure C(ℝ, ℝ)), f 0 = 0 := by
    let E := fun f : C(ℝ, ℝ) => f 0
    have he : Continuous E := continuous_eval_const 0
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη he
    have hmap (n : ℕ) : ((μ (k n)).map E : Measure ℝ) = Measure.dirac 0 :=
      (Measure.map_congr (hpin (k n))).trans (by simp [Measure.map_const])
    have heq : η.map E = (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by
      apply tendsto_nhds_unique ht
      refine tendsto_const_nhds.congr fun n => ?_
      exact (ProbabilityMeasure.toMeasure_injective (a₂ := ⟨Measure.dirac 0, inferInstance⟩) (hmap n)).symm
    exact (HasLaw.mk he.measurable.aemeasurable
      (congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ)) heq)).ae_eq_of_dirac
  apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := Set.univ) dense_univ
  intro m a
  let J := insert 0 (Finset.univ.image (fun i => (a i : ℝ)))
  let e := J.orderIsoOfFin (k := J.card) rfl
  let x := J.orderEmbOfFin (k := J.card) rfl
  let i₀ := e.symm ⟨0, Finset.mem_insert_self _ _⟩
  have hx₀ : x i₀ = 0 := by simp [i₀, x, e, ← Finset.coe_orderIsoOfFin_apply]
  let : Nonempty (Fin J.card) := ⟨i₀⟩
  let E (f : C(ℝ, ℝ)) (i : Fin J.card) := f (x i)
  have hE := FieldProbability.continuous_fieldMarginal_eval x
  let μ' n := FieldProbability.fieldMarginal x (μ (k n))
  let η' := FieldProbability.fieldMarginal x η
  let W' := FieldProbability.fieldMarginal x W
  have hη' : Tendsto μ' atTop (𝓝 η') :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη hE
  have hUI (d : Fin J.card → ℝ) : FieldProbability.UniformlyIntegrableLaws μ' (km4BpathPrice d) := by
    obtain ⟨B, hB⟩ := bpath_price_second (μ ∘ k) x d
      (fun i => let ⟨M, hM⟩ := hmoment (x i); ⟨M, fun n => hM (k n)⟩)
    apply FieldProbability.uniformlyIntegrableLaws_of_moment_bound 2 (by norm_num) B
    intro n
    rw [FieldProbability.toMeasure_fieldMarginal, lintegral_map]
    · exact hB n
    · simp only [Real.rpow_two, sq_abs]
      fun_prop
    · exact hE.measurable
  have htest (d : Fin J.card → ℝ) :
      (∫ y, km4BpathPrice d y ∂(η' : Measure _)) =
      (∫ y, km4BpathPrice d y ∂(W' : Measure _)) := by
    apply tendsto_nhds_unique
      (FieldProbability.tendsto_integral_of_tendsto_of_uniformlyIntegrableLaws hη'
        (km4BpathPrice d) (hUI d)).2.2
    have hread (V : ProbabilityMeasure C(ℝ, ℝ)) :
        (∫ y, km4BpathPrice d y ∂(FieldProbability.fieldMarginal x V : Measure (Fin J.card → ℝ))) =
          ∫ f : C(ℝ, ℝ), ⨅ i, d i + f (x i) ∂(V : Measure C(ℝ, ℝ)) := by
      rw [FieldProbability.toMeasure_fieldMarginal,
        integral_map hE.measurable.aemeasurable (km4BpathPrice d).continuous.aestronglyMeasurable]
      rfl
    rw [hread]
    simp_rw [μ', hread]
    exact (hprice _ x x.strictMono d).comp hk.tendsto_atTop
  have hcoord (i : Fin J.card) : Integrable (fun y : Fin J.card → ℝ => y i) (η' : Measure _) := by
    let g : C((Fin J.card → ℝ), ℝ) := ⟨fun y => y i, continuous_apply i⟩
    obtain ⟨M, hM⟩ := hmoment (x i)
    have hUI' : FieldProbability.UniformlyIntegrableLaws μ' g := by
      apply FieldProbability.uniformlyIntegrableLaws_of_moment_bound 2 (by norm_num) M
      intro n
      rw [FieldProbability.toMeasure_fieldMarginal, lintegral_map]
      · exact hM (k n)
      · simp only [Real.rpow_two, sq_abs]
        fun_prop
      · exact hE.measurable
    exact (FieldProbability.tendsto_integral_of_tendsto_of_uniformlyIntegrableLaws hη' g hUI').2.1
  have hcoordW (i : Fin J.card) : Integrable (fun y : Fin J.card → ℝ => y i) (W' : Measure _) := by
    rw [FieldProbability.toMeasure_fieldMarginal,
      integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable hE.measurable.aemeasurable]
    obtain ⟨G, hG, henv⟩ := km4_bpath_brownian_envelope (|x i|.toNNReal)
    refine hG.mono' (ContinuousMap.measurable_eval (x i)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun f => by
      rw [Real.norm_eq_abs]
      exact henv f _ (by rw [Real.coe_toNNReal _ (abs_nonneg _)])
  have hpinMap (V : ProbabilityMeasure C(ℝ, ℝ))
      (hV : ∀ᵐ f ∂(V : Measure C(ℝ, ℝ)), f 0 = 0) :
      ∀ᵐ y ∂(FieldProbability.fieldMarginal x V : Measure (Fin J.card → ℝ)), y i₀ = 0 := by
    rw [FieldProbability.toMeasure_fieldMarginal, ae_map_iff hE.measurable.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply i₀) measurable_const)]
    simpa only [hx₀] using hV
  have hsame : η' = W' := by
    apply km4_eq_of_minimum_tests η' W' _ hcoord hcoordW
    intro u c
    let d (i : Fin J.card) := if i = i₀ then min u (-c i₀) else -c i
    exact (integral_congr_ae ((hpinMap η hpinned).mono (bpath_cap_eq_price i₀ u c))).trans
      ((htest d).trans (integral_congr_ae
        ((hpinMap W (Brownian.is_two_sided_brownian_brownianLaw 2 0).1).mono
          fun y hy => (bpath_cap_eq_price i₀ u c y hy).symm)))
  let p (i : Fin m) := e.symm ⟨a i, Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun i => (a i : ℝ)) (Finset.mem_univ i))⟩
  let reindex (y : Fin J.card → ℝ) (i : Fin m) := y (p i)
  have hp (i : Fin m) : x (p i) = a i := by
    simp [p, x, e, ← Finset.coe_orderIsoOfFin_apply]
  have hr : Measurable reindex := .of_eval fun i => measurable_pi_apply (p i)
  apply ProbabilityMeasure.toMeasure_injective
  have hmap := congrArg (fun L : ProbabilityMeasure (Fin J.card → ℝ) =>
    (L : Measure (Fin J.card → ℝ)).map reindex) hsame
  simpa only [η', W', FieldProbability.toMeasure_fieldMarginal, Measure.map_map hr hE.measurable,
    Function.comp_def, reindex, hp] using hmap

end FPPFluctuations.Landscape.Lattice
