module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionLocal
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Strip.MovingVector
import FPPFluctuations.Landscape.Main.Lattice.Tubepath.Approximation
import FPPFluctuations.Landscape.Main.Lattice.Glue.FullCoupling
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Tube.JointLaw
import FPPFluctuations.Landscape.Main.Lattice.Tube.Approximation

/-! Local dependence of every subsequential field limit, ls:959–975. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

/-- The tube coupling gives the local dependence criterion for any weak limit. -/
theorem km4_limit_local
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    criterion_local μ := by
  classical
  let θn i := θ (subseq i)
  let U i := latticeUnits g σ (θn i) (hσ.2.1 (θn i)) (hg₂ (θn i))
  have hsub := km4_tube_subseq_atTop _hs
  obtain ⟨c, _, hc, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨C, hC, Cp, hCp, htube⟩ := km4_tube_approx F P g ζ σ hσ hg₂ _hU _hP _hg
  refine ⟨C, hC, Cp, hCp, ?_⟩
  intro t ht ρ hρ r k x y hxy ε hε
  obtain ⟨i₀, hlarge⟩ := eventually_atTop.mp (hsub.eventually (htube t ρ ht hρ k x y hxy))
  let ur i j := roundedLatticeVertex (subseq i) (θn i) (U i) (x j) 0
  let vr i j := roundedLatticeVertex (subseq i) (θn i) (U i) (y j) t
  -- Extend the endpoint sequence over the finite prefix for the vector convergence theorem.
  let u i j := if i₀ ≤ i then ur i j else vtx 0 0
  let v i j := if i₀ ≤ i then vr i j else vtx 2 0
  have hgap (i : ℕ+) (j : Fin k) : (u i j).1 + 2 ≤ (v i j).1 := by
    by_cases hi : i₀ ≤ i
    · obtain ⟨h, _, _, _, _, _⟩ := hlarge i hi (θn i)
      simpa only [u, v, ite_eq_left hi] using h j
    · simp only [u, v, ite_eq_right hi]
      change (0 : ℤ) + 2 ≤ 2
      norm_num
  let X i (w : Config 1) j := stripReward (subseq i) g (θn i) (U i) w (u i j) (v i j) (hgap i j)
  let q (j : Fin k) : R4up := ⟨(x j, 0, y j, t), ht⟩
  let Y (K : Field) j := K (q j)
  have hp (j : Fin k) : Tendsto (fun i => latticePairPoint (subseq i) (θn i) (U i)
      (u i j) (v i j) (by have := hgap i j; omega)) atTop (𝓝 (q j)) := by
    refine km4_tube_tendsto_rounded_pair _hs hc (fun i => (hbounds (θn i)).1)
      (x j) (y j) t ht (fun i => u i j) (fun i => v i j) (fun i => by have := hgap i j; omega) ?_
    filter_upwards [eventually_ge_atTop i₀] with i hi
    exact ⟨ite_eq_left hi, ite_eq_left hi⟩
  obtain ⟨hY, hX, hweak⟩ :=
    km4_strip_vector_tendsto F P g ζ σ hσ hg₂ _hU _hP _hg θ μ subseq _hs u v hgap q hp _hl
  -- Only indices on the tail can be selected for the final estimate.
  have hwitness (i : ℕ+) :
      ∃ (N : ℕ) (z : Fin N → ℝ) (W : Config 1 → Fin N → ℝ)
        (A : ∀ j : Fin k, (LocalIndices z (x j) (C * r) → ℝ) → ℝ),
        Measurable W ∧ (i₀ ≤ i →
          iIndepFun (fun l w => W w l) P ∧
          (∀ j, Measurable (A j) ∧ Monotone (A j)) ∧
          (∀ᵐ w ∂P, ∀ j, A j (fun l => W w l) ≤ X i w j) ∧
          ∀ a p : ℝ, 0 < p →
            P {w | ∃ j, x j ∈ Icc a (a + t ^ ((2 : ℝ) / 3)) ∧
                A j (fun l => W w l) < X i w j} ≤ ENNReal.ofReal (Cp p * ρ ^ (-p))) := by
    by_cases hi : i₀ ≤ i
    · obtain ⟨h, N, z, W, A, hW, hind, hA, hle, hbad⟩ := hlarge i hi (θn i)
      refine ⟨N, z, W, A, hW, fun _ => ⟨hind, hA, ?_, ?_⟩⟩
      · simpa only [X, u, v, ite_eq_left hi] using hle
      · simpa only [X, u, v, ite_eq_left hi] using hbad
    · exact ⟨0, 0, fun _ => 0, fun _ _ => 0, measurable_const, fun hi' => (hi hi').elim⟩
  choose N z W A hW htail using hwitness
  let ν : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
  let η (i : ℕ+) := ν.map (fun w => (W i w, X i w))
  have hη (i : ℕ+) : (η i).map Prod.snd = ν.map (X i) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P.map (fun w => (W i w, X i w))).map Prod.snd = P.map (X i)
    rw [Measure.map_map measurable_snd ((hW i).prodMk (hX i))]
    rfl
  have hweak' : Tendsto (fun i => (η i).map Prod.snd) atTop (𝓝 (μ.map Y)) :=
    hweak.congr fun i => (hη i).symm
  have hclose := km4_close_vector_coupling N μ η Y hY hweak' ε hε
  obtain ⟨i, hi, Q, hfst, hsnd, hdist⟩ := ((eventually_ge_atTop i₀).and hclose).exists
  obtain ⟨hind, hA, hle, hbad⟩ := htail i hi
  let S (w : Fin (N i) → ℝ) j := A i j (fun l => w l)
  have hS : Measurable S :=
    measurable_pi_iff.mpr fun j =>
      (hA j).1.comp (measurable_pi_iff.mpr fun l => measurable_pi_apply l.val)
  obtain ⟨R, hR, hRind, hRupper, hRlower⟩ :=
    km4_tube_project_coupling P μ (W i) (X i) Y S (hW i) (hX i) hY hS hind hle
      ε hε Q hfst hsnd hdist
  refine ⟨N i, z i, R, A i, hR, hRind, hA, hRupper, ?_⟩
  intro a p hp
  exact hRlower {j | x j ∈ Icc a (a + t ^ ((2 : ℝ) / 3))} (Cp p * ρ ^ (-p))
    (mul_nonneg (hCp p hp).le (Real.rpow_nonneg (zero_le_one.trans hρ) _)) (hbad a p hp)

end FPPFluctuations.Landscape.Lattice
