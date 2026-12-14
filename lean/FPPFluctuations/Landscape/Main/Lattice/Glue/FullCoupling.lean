module

public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import FPPFluctuations.Landscape.Main.Lattice.Glue.VectorCoupling
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Lift the finite-vector coupling in landscape.tex, line 974, by conditioning both
original laws on their vector readouts. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

private theorem parallel_marginals {A B V : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V]
    (P : Measure (V × V)) (K : Kernel V A) (L : Kernel V B)
    [IsMarkovKernel K] [IsMarkovKernel L] :
    ((K ∥ₖ L) ∘ₘ P).map Prod.fst = K ∘ₘ P.map Prod.fst ∧
    ((K ∥ₖ L) ∘ₘ P).map Prod.snd = L ∘ₘ P.map Prod.snd := by
  constructor
  · ext s hs
    rw [Measure.map_apply measurable_fst hs,
      Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _),
      Measure.bind_apply hs K.aemeasurable, lintegral_map (K.measurable_coe hs) measurable_fst]
    congr with w
    rw [← Set.prod_univ, Kernel.parallelComp_apply_prod, measure_univ, mul_one]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs,
      Measure.bind_apply (measurable_snd hs) (Kernel.aemeasurable _),
      Measure.bind_apply hs L.aemeasurable, lintegral_map (L.measurable_coe hs) measurable_snd]
    congr with w
    rw [← Set.univ_prod, Kernel.parallelComp_apply_prod, measure_univ, one_mul]

private theorem condDistrib_id_map_readout {A V : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure A) [IsFiniteMeasure μ] {f : A → V} (hf : Measurable f) :
    (condDistrib id f μ).map f =ᵐ[μ.map f] Kernel.id := by
  exact (condDistrib_comp (μ := μ) hf.aemeasurable aemeasurable_id hf).symm.trans
    (condDistrib_self hf.aemeasurable)

private theorem lift_vector_coupling {A B V : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    {f : A → V} {g : B → V} (hf : Measurable f) (hg : Measurable g)
    (P : ProbabilityMeasure (V × V))
    (hP₁ : P.toMeasure.map Prod.fst = μ.toMeasure.map f)
    (hP₂ : P.toMeasure.map Prod.snd = ν.toMeasure.map g) :
    ∃ Q : ProbabilityMeasure (A × B),
      Q.toMeasure.map Prod.fst = μ.toMeasure ∧
      Q.toMeasure.map Prod.snd = ν.toMeasure ∧
      Q.toMeasure.map (Prod.map f g) = P.toMeasure := by
  let K := condDistrib id f μ.toMeasure
  let L := condDistrib id g ν.toMeasure
  let Q : ProbabilityMeasure (A × B) := ⟨(K ∥ₖ L) ∘ₘ P.toMeasure, inferInstance⟩
  have hm := parallel_marginals P.toMeasure K L
  have hK : K ∘ₘ P.toMeasure.map Prod.fst = μ.toMeasure := by
    rw [hP₁]
    simpa only [Measure.map_id] using condDistrib_comp_map (μ := μ.toMeasure)
      hf.aemeasurable (aemeasurable_id : AEMeasurable id μ.toMeasure)
  have hL : L ∘ₘ P.toMeasure.map Prod.snd = ν.toMeasure := by
    rw [hP₂]
    simpa only [Measure.map_id] using condDistrib_comp_map (μ := ν.toMeasure)
      hg.aemeasurable (aemeasurable_id : AEMeasurable id ν.toMeasure)
  refine ⟨Q, hm.1.trans hK, hm.2.trans hL, ?_⟩
  have hfst : Measure.QuasiMeasurePreserving Prod.fst P.toMeasure (μ.toMeasure.map f) :=
    hP₁ ▸ measurable_fst.quasiMeasurePreserving P.toMeasure
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd P.toMeasure (ν.toMeasure.map g) :=
    hP₂ ▸ measurable_snd.quasiMeasurePreserving P.toMeasure
  have hpushed : (K ∥ₖ L).map (Prod.map f g) =ᵐ[P.toMeasure] Kernel.id := by
    filter_upwards [hfst.ae_eq_comp (condDistrib_id_map_readout μ.toMeasure hf),
      hsnd.ae_eq_comp (condDistrib_id_map_readout ν.toMeasure hg)] with w hw₁ hw₂
    change (K.map f) w.1 = Kernel.id w.1 at hw₁
    change (L.map g) w.2 = Kernel.id w.2 at hw₂
    rw [Kernel.map_apply _ (hf.prodMap hg), Kernel.parallelComp_apply,
      ← Measure.map_prod_map _ _ hf hg, ← Kernel.map_apply _ hf, ← Kernel.map_apply _ hg,
      hw₁, hw₂, ← Kernel.parallelComp_apply, Kernel.id_parallelComp_id]
  change ((K ∥ₖ L) ∘ₘ P.toMeasure).map (Prod.map f g) = P.toMeasure
  rw [Measure.map_comp _ _ (hf.prodMap hg), Measure.comp_congr hpushed, Measure.id_comp]

/-- At sufficiently large indices the limiting readout and the strip vector can be coupled
within `ε` off an event of mass at most `ε`, preserving both original marginals. -/
theorem km4_close_vector_coupling {k : ℕ} (N : ℕ+ → ℕ)
    (μ : FieldLaw) (η : (n : ℕ+) → ProbabilityMeasure ((Fin (N n) → ℝ) × (Fin k → ℝ)))
    (Y : Field → (Fin k → ℝ)) (_hY : Measurable Y)
    (_h : Tendsto (fun n => (η n).map Prod.snd) atTop
      (𝓝 (μ.map Y))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      let E := (Fin (N n) → ℝ) × (Fin k → ℝ)
      ∃ Q : ProbabilityMeasure (Field × E),
        (Q : Measure (Field × E)).map Prod.fst = (μ : Measure Field) ∧
        (Q : Measure (Field × E)).map Prod.snd = (η n : Measure E) ∧
        (Q : Measure (Field × E)) {w | ε < dist (Y w.1) w.2.2} ≤ ENNReal.ofReal ε := by
  let : LocallyCompactSpace R4up :=
    (show IsOpen {z : ℝ × ℝ × ℝ × ℝ | z.2.1 < z.2.2.2} from
      isOpen_lt (by fun_prop) (by fun_prop)).locallyCompactSpace
  let : PolishSpace Field := FieldProbability.polishSpace_continuousMap_real R4up
  intro ε hε
  filter_upwards [km4_eventually_couple_vectors (μ.map Y) (fun n ↦ (η n).map Prod.snd) _h hε]
    with n hn
  obtain ⟨P, hP₁, hP₂, hbad⟩ := hn
  rw [ProbabilityMeasure.toMeasure_map] at hP₁ hP₂
  obtain ⟨Q, hQ₁, hQ₂, hmap⟩ := lift_vector_coupling μ (η n) _hY measurable_snd P hP₁ hP₂
  refine ⟨Q, hQ₁, hQ₂, ?_⟩
  have hs : MeasurableSet {w : (Fin k → ℝ) × (Fin k → ℝ) | ε < dist w.1 w.2} :=
    measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  rw [← hmap, Measure.map_apply (_hY.prodMap measurable_snd) hs] at hbad
  exact hbad

end FPPFluctuations.Landscape.Lattice
