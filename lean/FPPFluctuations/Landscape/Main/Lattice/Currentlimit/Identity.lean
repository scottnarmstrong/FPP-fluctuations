module

public import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Functional
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
public import FPPFluctuations.Landscape.Main.Lattice.Join.Locus
public import CurvatureVariance.Infra.FPP.Translation
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Join.ScaledIdentity

/-! Within one cell the one-cut objective is linear between the nodes `y_k`, so the minimum over
the integer heights `k` in eq:scaledjoin is the infimum over all real `y` of
`X_n (y - o) + d (y - x) - S y`, where `S` is the strip line, `X_n` the flat factor and
`o = (j₀ - θ r) / a` the node offset (landscape.tex, lines 1029–1044). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology

/-- An interpolated value is at least the smaller of the two nodes of its cell. -/
theorem km4_min_le_linInterp (h : ℤ → ℝ) (u : ℝ) :
    min (h ⌊u⌋) (h (⌊u⌋ + 1)) ≤ linInterp h u := by
  have h0 : 0 ≤ u - ⌊u⌋ := sub_nonneg.mpr (Int.floor_le u)
  have h1 : u - ⌊u⌋ ≤ 1 := by linarith [Int.lt_floor_add_one u]
  unfold linInterp
  rcases le_total (h ⌊u⌋) (h (⌊u⌋ + 1)) with hle | hle
  · rw [min_eq_left hle]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hle)]
  · rw [min_eq_right hle]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hle)]

/-- The interpolation of a node sequence along an increasing affine reparametrization has the
same infimum as the nodes. -/
theorem km4_isGLB_linInterp {h : ℤ → ℝ} {V : ℝ} (hV : IsGLB (range h) V) {α c : ℝ}
    (hα : 0 < α) : IsGLB (range fun y => linInterp h (α * y + c)) V := by
  have hnode (k : ℤ) : linInterp h (α * (((k : ℝ) - c) / α) + c) = h k := by
    rw [show α * (((k : ℝ) - c) / α) + c = (k : ℝ) by field_simp; ring, linInterp_intCast]
  have hcell := km4_min_le_linInterp h
  constructor
  · rintro _ ⟨y, rfl⟩
    exact le_trans (le_min (hV.1 ⟨_, rfl⟩) (hV.1 ⟨_, rfl⟩)) (hcell _)
  · intro z hz
    apply hV.2
    rintro _ ⟨k, rfl⟩
    have : z ≤ linInterp h (α * (((k : ℝ) - c) / α) + c) := hz ⟨((k : ℝ) - c) / α, rfl⟩
    rwa [hnode] at this

/-- The continuum one-cut objective is the interpolation of the node objective of
eq:scaledjoin. -/
theorem km4_clObjective_eq_linInterp (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (i : ℤ) (N : ℕ+) (q : ℝ) (j₀ : ℤ)
    (b : Ioi (0 : ℝ)) (d : ℝ) (w : Config 1)
    (h₀ : translate (vtx (r : ℕ) 0) w ∈ flatProfileLocus N q) (y : ℝ) :
    let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let F₀ := flatProfilePath N q ⟨_, h₀⟩
    clObjective d (km4StripLine n g θ U r hr i w)
        (km4FlatFactor N q j₀ ⟨a, mul_pos U.transverse_pos (by positivity)⟩ b
          (fun i j => stripCost 0 (N : ℕ) (translate (vtx (r : ℕ) 0) w) i j))
        (((j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a) ((i : ℝ) / a) y =
      linInterp (fun k : ℤ => (F₀ k - F₀ j₀) / b +
          d * (((k : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a - (i : ℝ) / a) -
          stripReward n g θ U w (vtx 0 i) (vtx (r : ℕ) k) (km4_stripLine_gap r hr i k))
        (a * y + (θ : ℝ) * ((r : ℕ) : ℝ)) := by
  intro a F₀
  have ha : 0 < a := mul_pos U.transverse_pos (by positivity)
  have hb : (0 : ℝ) < b := b.2
  have hflat := km4_flatFactor_eq N q j₀ ⟨a, ha⟩ b ⟨_, h₀⟩
  change clObjective d _ (km4FlatFactor N q j₀ ⟨a, ha⟩ b
    (fun i j => stripCost 0 (N : ℕ) (⟨_, h₀⟩ : flatProfileLocus N q).1 i j)) _ _ y = _
  rw [hflat]
  have hu : (j₀ : ℝ) + a * (y - ((j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a) =
      a * y + (θ : ℝ) * ((r : ℕ) : ℝ) := by
    field_simp
    ring
  simp only [clObjective, km4StripLine, anchoredFlatPath, ContinuousMap.coe_mk]
  rw [hu]
  have hF (z : ℝ) : F₀ z = linInterp (fun k : ℤ => tiltedStripProfile N q k
      ⟨(⟨_, h₀⟩ : flatProfileLocus N q).1, (⟨_, h₀⟩ : flatProfileLocus N q).2 k⟩) z := rfl
  simp only [hF, linInterp_intCast]
  change (flatProfilePath N q ⟨_, h₀⟩ (a * y + (θ : ℝ) * ((r : ℕ) : ℝ)) -
      flatProfilePath N q ⟨_, h₀⟩ (j₀ : ℝ)) / b + _ - _ = _
  simp only [flatProfilePath, ContinuousMap.coe_mk, linInterp_intCast]
  unfold linInterp
  have hy : y = ((a * y + (θ : ℝ) * ((r : ℕ) : ℝ)) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a := by
    field_simp
    ring
  generalize a * y + (θ : ℝ) * ((r : ℕ) : ℝ) = u at hy ⊢
  subst hy
  push_cast
  field_simp
  ring

/-- Almost surely every component of the joint one-cut vector is the infimum over all real `y` of
its continuum objective. -/
theorem km4_current_vector_isGLB
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) (n : ℕ+) (θ : Slope)
    (U : LatticeUnits) (r N : ℕ+) (hr : 2 ≤ (r : ℕ)) (j₀ : ℤ) (d : ℝ) {l : ℕ}
    (i : Fin l → ℤ) :
    let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let q := slopeTilt g θ - d * b / a
    (∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) →
    ∀ᵐ w ∂P, ∃ hw : w ∈ km4CurrentLocus r N q i, ∀ e,
      IsGLB (range (clObjective d (km4StripLine n g θ U r hr (i e) w)
        (km4FlatFactor N q j₀ ⟨a, mul_pos U.transverse_pos (by positivity)⟩
          ⟨b, mul_pos U.height_pos (by positivity)⟩
          (fun i j => stripCost 0 (N : ℕ) (translate (vtx (r : ℕ) 0) w) i j))
        (((j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a) ((i e : ℝ) / a)))
        (km4CurrentVector n g θ U r N q i j₀ ⟨w, hw⟩ e) := by
  intro a b q hq
  obtain ⟨v, hv, hqv⟩ := hq
  have hloc := (km4_current_locus F P hU hP g hg v hv r N i).2
  rw [← hqv] at hloc
  have hjoin (e : Fin l) := km4_scaled_join F P hU hP g hg n θ U r N hr (i e) j₀ d ⟨v, hv, hqv⟩
  filter_upwards [hloc, ae_all_iff.mpr hjoin] with w hw hj
  refine ⟨hw, fun e => ?_⟩
  obtain ⟨h₀, _, hglb⟩ := hj e
  have ha : 0 < a := mul_pos U.transverse_pos (by positivity)
  have heq := km4_clObjective_eq_linInterp n g θ U r hr (i e) N q j₀
    ⟨b, mul_pos U.height_pos (by positivity)⟩ d w h₀
  simp only at heq
  rw [show clObjective d (km4StripLine n g θ U r hr (i e) w) _ _ _ = _ from funext heq]
  exact km4_isGLB_linInterp hglb ha

end FPPFluctuations.Landscape.Lattice
