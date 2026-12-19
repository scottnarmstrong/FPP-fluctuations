module

public import KPZDirectedLandscape.Frozen.Defs.FieldAt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The truncated backward functional of landscape.tex, lines 1036–1058: the minimum over a
compact window of `X (y - o) + d (y - x) - S y`. It is jointly continuous in the row `S`, the
profile `X`, the node offset `o` and the start `x`; a field row depends continuously on the field,
the time and the start. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape Set Filter
open scoped Topology

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

/-- The row of a field from the start `x` at time `0` to the time `s`. -/
def clRow (K : Field) (s : Ioi (0 : ℝ)) (x : ℝ) : C(ℝ, ℝ) :=
  ⟨fun y => fieldAt K 0 s s.2 x y,
    K.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩

/-- The objective `X (y - o) + d (y - x) - S y` of the backward value. -/
def clObjective (d : ℝ) (S X : C(ℝ, ℝ)) (o x y : ℝ) : ℝ :=
  X (y - o) + d * (y - x) - S y

/-- The minimum of the objective over the window `[-Y, Y]`. -/
noncomputable def clTrunc (Y d : ℝ) (S X : C(ℝ, ℝ)) (o x : ℝ) : ℝ :=
  sInf (clObjective d S X o x '' Icc (-Y) Y)

theorem km4_continuous_clRow :
    Continuous (fun p : Field × Ioi (0 : ℝ) × ℝ => clRow p.1 p.2.1 p.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (Field × Ioi (0 : ℝ) × ℝ) × ℝ =>
    q.1.1 ⟨(q.1.2.2, 0, q.2, (q.1.2.1 : ℝ)), q.1.2.1.2⟩)
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (Continuous.subtype_mk (by fun_prop) _))

theorem km4_continuous_clObjective (d : ℝ) :
    Continuous (fun q : (C(ℝ, ℝ) × C(ℝ, ℝ) × ℝ × ℝ) × ℝ =>
      clObjective d q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  unfold clObjective
  have h1 : Continuous (fun q : (C(ℝ, ℝ) × C(ℝ, ℝ) × ℝ × ℝ) × ℝ =>
      q.1.2.1 (q.2 - q.1.2.2.1)) :=
    continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      (by fun_prop))
  have h2 : Continuous (fun q : (C(ℝ, ℝ) × C(ℝ, ℝ) × ℝ × ℝ) × ℝ => q.1.1 q.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact (h1.add (by fun_prop)).sub h2

theorem km4_continuous_clTrunc (Y d : ℝ) :
    Continuous (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) × ℝ × ℝ => clTrunc Y d p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  isCompact_Icc.continuous_sInf
    (f := fun (p : C(ℝ, ℝ) × C(ℝ, ℝ) × ℝ × ℝ) y => clObjective d p.1 p.2.1 p.2.2.1 p.2.2.2 y)
    (km4_continuous_clObjective d)

private theorem cl_sInf_le_add {f g : ℝ → ℝ} {Y ε : ℝ} (hY : 0 ≤ Y) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ y ∈ Icc (-Y) Y, f y ≤ g y + ε) :
    sInf (f '' Icc (-Y) Y) ≤ sInf (g '' Icc (-Y) Y) + ε := by
  have hne : (Icc (-Y) Y).Nonempty := ⟨0, by constructor <;> linarith⟩
  obtain ⟨z, hz, hzeq⟩ := (isCompact_Icc.image_of_continuousOn hg.continuousOn).sInf_mem
    (hne.image g)
  rw [← hzeq]
  exact (csInf_le (isCompact_Icc.bddBelow_image hf.continuousOn) (mem_image_of_mem f hz)).trans
    (h z hz)

/-- Changing the row by at most `ε` on the window changes the truncated minimum by at most `ε`. -/
theorem km4_abs_clTrunc_sub_le {Y d ε : ℝ} (hY : 0 ≤ Y) (S S' X : C(ℝ, ℝ)) (o x : ℝ)
    (h : ∀ y ∈ Icc (-Y) Y, |S y - S' y| ≤ ε) :
    |clTrunc Y d S X o x - clTrunc Y d S' X o x| ≤ ε := by
  have hc (T : C(ℝ, ℝ)) : Continuous (clObjective d T X o x) := by
    unfold clObjective
    fun_prop
  have h₁ := cl_sInf_le_add hY (hc S) (hc S') (ε := ε) fun y hy => by
    have := (abs_le.mp (h y hy)).1
    unfold clObjective
    linarith
  have h₂ := cl_sInf_le_add hY (hc S') (hc S) (ε := ε) fun y hy => by
    have := (abs_le.mp (h y hy)).2
    unfold clObjective
    linarith
  unfold clTrunc
  rw [abs_le]
  constructor <;> linarith

/-- If a continuous objective with infimum `V` grows linearly and takes a value at most `U` in the
window, the window is wide enough to compute `V`. -/
theorem km4_sInf_Icc_eq_of_isGLB {O : ℝ → ℝ} (hO : Continuous O) {V U W Y y₀ : ℝ}
    (hV : IsGLB (range O) V) (hy₀ : y₀ ∈ Icc (-Y) Y) (hU : O y₀ ≤ U)
    (hW : ∀ y, |y| - W ≤ O y) (hY : U + W < Y) :
    sInf (O '' Icc (-Y) Y) = V := by
  have hbdd : BddBelow (O '' Icc (-Y) Y) := isCompact_Icc.bddBelow_image hO.continuousOn
  have hY0 : 0 ≤ Y := by linarith [hy₀.1, hy₀.2]
  apply le_antisymm
  · apply hV.2
    rintro _ ⟨y, rfl⟩
    by_cases hy : y ∈ Icc (-Y) Y
    · exact csInf_le hbdd (mem_image_of_mem O hy)
    · have hy' : Y < |y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hy | hy
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          exact hy
      refine (csInf_le hbdd (mem_image_of_mem O hy₀)).trans ?_
      linarith [hW y]
  · exact le_csInf (Set.Nonempty.image O ⟨y₀, hy₀⟩)
      (by rintro _ ⟨y, -, rfl⟩; exact hV.1 (mem_range_self y))

/-- A jointly continuous family converges uniformly on compact sets along converging
parameters. -/
theorem km4_tendstoUniformlyOn_of_continuous {A X E : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [PseudoMetricSpace E] {F : A × X → E} (hF : Continuous F)
    {ι : Type*} {l : Filter ι} {p : ι → A} {p₀ : A} (hp : Tendsto p l (𝓝 p₀))
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k x => F (p k, x)) (fun x => F (p₀, x)) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdist : Continuous fun q : A × X => dist (F (p₀, q.2)) (F q) :=
    (hF.comp (continuous_const.prodMk continuous_snd)).dist hF
  refine hp.eventually (p := fun π => ∀ x ∈ K, dist (F (p₀, x)) (F (π, x)) < ε) ?_
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  exact hdist.continuousAt.eventually_lt continuousAt_const (by simpa only [dist_self] using hε)

end FPPFluctuations.Landscape.Lattice
