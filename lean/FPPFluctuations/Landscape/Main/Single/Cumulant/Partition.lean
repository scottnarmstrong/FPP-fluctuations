module

public import FPPFluctuations.Landscape.Main.Single.Moment.Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import FPPFluctuations.Landscape.Main.Single.Cumulant.LogSeries
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.Finset.Sort

/-!
Square-free differentiation of a logarithm via the partition form of the chain rule.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private def cumulantBlock {n : ℕ} (p : OrderedFinpartition n) (i : Fin p.length) :
    Finset (Fin n) :=
  Finset.univ.map ⟨p.emb i, (p.emb_strictMono i).injective⟩

private theorem mem_cumulantBlock {n : ℕ} (p : OrderedFinpartition n) (i : Fin p.length)
    (j : Fin n) : j ∈ cumulantBlock p i ↔ j ∈ range (p.emb i) := by
  simp [cumulantBlock, Set.mem_range]

private theorem cumulantBlock_nonempty {n : ℕ} (p : OrderedFinpartition n) (i : Fin p.length) :
    (cumulantBlock p i).Nonempty :=
  ⟨p.emb i ⟨0, p.partSize_pos i⟩, (mem_cumulantBlock p i _).mpr ⟨_, rfl⟩⟩

private theorem cumulantBlock_max {n : ℕ} (p : OrderedFinpartition n) (i : Fin p.length) :
    (cumulantBlock p i).max' (cumulantBlock_nonempty p i) =
      p.emb i ⟨p.partSize i - 1, Nat.sub_one_lt_of_lt (p.partSize_pos i)⟩ := by
  refine le_antisymm ?_ (Finset.le_max' _ _ ((mem_cumulantBlock p i _).mpr ⟨_, rfl⟩))
  obtain ⟨j, hj⟩ := (mem_cumulantBlock p i _).mp (Finset.max'_mem _ _)
  rw [← hj]
  exact (p.emb_strictMono i).monotone (by change j.val ≤ p.partSize i - 1; omega)

private theorem cumulantBlock_injective {n : ℕ} (p : OrderedFinpartition n) :
    Function.Injective (cumulantBlock p) := by
  intro i j h
  apply p.parts_strictMono.injective
  change p.emb i _ = p.emb j _
  rw [← cumulantBlock_max, ← cumulantBlock_max]
  congr 1

private def cumulantUnordered {n : ℕ} (p : OrderedFinpartition n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique (Finset.univ.image (cumulantBlock p))
    (fun _ _ => Finset.subset_univ _) (by
      intro j _
      obtain ⟨i, hi⟩ := p.cover j
      refine ⟨cumulantBlock p i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (mem_cumulantBlock p i _).mpr hi⟩, ?_⟩
      rintro s ⟨hs, hj⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
      have hik : k = i := by
        by_contra hne
        exact Set.disjoint_left.mp (p.disjoint (mem_univ k) (mem_univ i) hne)
          ((mem_cumulantBlock p k _).mp hj) hi
      rw [hik]) (by
        intro he
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
        exact (cumulantBlock_nonempty p i).ne_empty hi)

private theorem cumulantUnordered_card {n : ℕ} (p : OrderedFinpartition n) :
    (cumulantUnordered p).parts.card = p.length := by
  change (Finset.univ.image (cumulantBlock p)).card = _
  rw [Finset.card_image_of_injective _ (cumulantBlock_injective p),
    Finset.card_univ, Fintype.card_fin]

private theorem cumulantUnordered_injective {n : ℕ} :
    Function.Injective (cumulantUnordered (n := n)) := by
  intro p q hpq
  have hparts : Finset.univ.image (cumulantBlock p) = Finset.univ.image (cumulantBlock q) :=
    congrArg Finpartition.parts hpq
  have hlen : p.length = q.length := by rw [← cumulantUnordered_card, hpq, cumulantUnordered_card]
  rcases p with ⟨l, ps, hp, pe, hpe, hpm, hpd, hpc⟩
  rcases q with ⟨m, qs, hq, qe, hqe, hqm, hqd, hqc⟩
  change l = m at hlen
  subst m
  let p : OrderedFinpartition n := ⟨l, ps, hp, pe, hpe, hpm, hpd, hpc⟩
  let q : OrderedFinpartition n := ⟨l, qs, hq, qe, hqe, hqm, hqd, hqc⟩
  let maxP (i : Fin l) := (cumulantBlock p i).max' (cumulantBlock_nonempty p i)
  let maxQ (i : Fin l) := (cumulantBlock q i).max' (cumulantBlock_nonempty q i)
  have hmaxP : StrictMono maxP := by simpa only [maxP, cumulantBlock_max] using hpm
  have hmaxQ : StrictMono maxQ := by simpa only [maxQ, cumulantBlock_max] using hqm
  have hmate (i : Fin l) : ∃ j : Fin l, cumulantBlock q j = cumulantBlock p i := by
    have hm : cumulantBlock p i ∈ Finset.univ.image (cumulantBlock q) := by
      rw [← hparts]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact ⟨j, hj⟩
  have hback (j : Fin l) : ∃ i : Fin l, cumulantBlock p i = cumulantBlock q j := by
    have hm : cumulantBlock q j ∈ Finset.univ.image (cumulantBlock p) := by
      rw [hparts]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  have hmax : maxP = maxQ := by
    apply (hmaxP.range_inj_of_wellFoundedLT hmaxQ).mp
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmate i
      exact ⟨j, by unfold maxQ maxP; congr 1⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hback j
      exact ⟨i, by unfold maxQ maxP; congr 1⟩
  have hblock (i : Fin l) : cumulantBlock p i = cumulantBlock q i := by
    obtain ⟨j, hj⟩ := hmate i
    have he : maxQ j = maxP i := by unfold maxQ maxP; congr 1
    rw [hmax] at he
    exact (by simpa only [hmaxQ.injective he] using hj.symm)
  have hs : ps = qs := by
    funext i
    simpa [p, q, cumulantBlock] using congrArg Finset.card (hblock i)
  subst qs
  have he : pe = qe := by
    funext i
    apply ((hpe i).range_inj_of_wellFoundedLT (hqe i)).mp
    ext x
    change x ∈ range (p.emb i) ↔ x ∈ range (q.emb i)
    rw [← mem_cumulantBlock, ← mem_cumulantBlock, hblock]
  subst qe
  rfl

private noncomputable def cumulantOrdered {n : ℕ}
    (p : Finpartition (Finset.univ : Finset (Fin n))) :
    {q : OrderedFinpartition n // cumulantUnordered q = p} := by
  classical
  let last (s : p.parts) : Fin n := s.val.max' (p.nonempty_of_mem_parts s.property)
  let maxima := p.parts.attach.image last
  have hLast : Function.Injective last := by
    intro a b hab
    apply Subtype.ext
    have ha : last a ∈ a.val := Finset.max'_mem _ _
    have hb : last a ∈ b.val := hab ▸ Finset.max'_mem _ _
    exact p.eq_of_mem_parts a.property b.property ha hb
  let f (s : p.parts) : maxima := ⟨last s, Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
  have hBij : Function.Bijective f := by
    refine ⟨fun a b h => hLast (congrArg Subtype.val h), ?_⟩
    intro b
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp b.property
    exact ⟨a, Subtype.ext ha⟩
  let iso := maxima.orderIsoOfFin rfl
  let e := iso.toEquiv.trans (Equiv.ofBijective f hBij).symm
  let block (i : Fin maxima.card) := (e i).val
  have hPos (i : Fin maxima.card) : 0 < (block i).card :=
    Finset.card_pos.mpr (p.nonempty_of_mem_parts (e i).property)
  let emb (i : Fin maxima.card) := (block i).orderEmbOfFin rfl
  have hRange (i : Fin maxima.card) : range (emb i) = (block i : Set (Fin n)) :=
    Finset.range_orderEmbOfFin _ _
  let q : OrderedFinpartition n := by
    refine ⟨maxima.card, fun i => (block i).card, hPos, fun i => emb i,
      fun i => (emb i).strictMono, ?_, ?_, ?_⟩
    · intro i j hij
      change emb i _ < emb j _
      rw [Finset.orderEmbOfFin_last rfl (hPos i), Finset.orderEmbOfFin_last rfl (hPos j)]
      change last (e i) < last (e j)
      have hIso (i : Fin maxima.card) : f (e i) = iso i :=
        (Equiv.ofBijective f hBij).apply_symm_apply (iso i)
      change (f (e i)).val < (f (e j)).val
      rw [hIso, hIso]
      exact iso.strictMono hij
    · intro i _ j _ hij
      change Disjoint (range (emb i)) (range (emb j))
      rw [hRange, hRange, Set.disjoint_left]
      intro x hxi hxj
      exact hij (e.injective (Subtype.ext
        (p.eq_of_mem_parts (e i).property (e j).property hxi hxj)))
    · intro x
      obtain ⟨s, hs, hx⟩ := p.exists_mem (Finset.mem_univ x)
      obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
      refine ⟨i, ?_⟩
      rw [hRange]
      change x ∈ (e i).val
      rwa [hi]
  refine ⟨q, Finpartition.ext ?_⟩
  have hb (i : Fin maxima.card) : cumulantBlock q i = block i := by
    change Finset.univ.map (emb i).toEmbedding = _
    exact Finset.map_orderEmbOfFin_univ _ _
  change Finset.univ.image (cumulantBlock q) = p.parts
  rw [show cumulantBlock q = block from funext hb]
  ext s
  constructor
  · intro hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact (e i).property
  · intro hs
    obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩

private theorem cumulantUnordered_surjective {n : ℕ} :
    Function.Surjective (cumulantUnordered (n := n)) := by
  classical
  intro p
  exact ⟨(cumulantOrdered p).val, (cumulantOrdered p).property⟩

/-- The mixed logarithmic derivative is the joint cumulant polynomial (ls:326). -/
theorem single_cumulant_eq_iteratedFDeriv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hExp : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P) :
    let G := fun z : Fin n → ℂ =>
      Complex.log (∫ w, Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P)
    iteratedFDeriv ℂ n G 0 (fun i j => if j = i then 1 else 0) =
      (singleCumulantPolynomial (fun I => ∫ w, ∏ i ∈ I, X i w ∂P) : ℂ) := by
  classical
  let M := fun z : Fin n → ℂ => ∫ w, Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P
  let v (i j : Fin n) : ℂ := if j = i then 1 else 0
  let m (I : Finset (Fin n)) : ℝ := ∫ w, ∏ i ∈ I, X i w ∂P
  change iteratedFDeriv ℂ n (Complex.log ∘ M) 0 v = (singleCumulantPolynomial m : ℂ)
  have hM : AnalyticAt ℂ M 0 := single_analyticAt_exp_moment P X hX hExp
  have hM0 : M 0 = 1 := by simp [M]
  have hlog : AnalyticAt ℂ Complex.log (M 0) := by
    rw [hM0]
    exact analyticAt_clog Complex.one_mem_slitPlane
  rw [iteratedFDeriv_comp hlog.contDiffAt hM.contDiffAt le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition,
    OrderedFinpartition.compAlongOrderFinpartition_apply, ftaylorSeries,
    OrderedFinpartition.applyOrderedFinpartition_apply, hM0]
  have term (p : OrderedFinpartition n) :
      iteratedFDeriv ℂ p.length Complex.log 1
        (fun i => iteratedFDeriv ℂ (p.partSize i) M 0 (v ∘ p.emb i)) =
      (-1 : ℂ) ^ ((cumulantUnordered p).parts.card - 1) *
        (((cumulantUnordered p).parts.card - 1).factorial : ℂ) *
        ∏ I ∈ (cumulantUnordered p).parts, (m I : ℂ) := by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    have hlen : 0 < p.length := by
      obtain ⟨i, _⟩ := p.cover ⟨0, hn⟩
      exact Nat.zero_lt_of_lt i.isLt
    have hderiv : iteratedDeriv p.length Complex.log 1 =
        (-1 : ℂ) ^ (p.length - 1) * ((p.length - 1).factorial : ℂ) := by
      nth_rw 1 [← Nat.sub_add_cancel hlen]
      simp only [iteratedDeriv_succ_log Complex.one_mem_slitPlane, one_zpow, mul_one]
    rw [cumulantUnordered_card, hderiv, smul_eq_mul, mul_comm]
    congr 1
    have hB (i : Fin p.length) :
        iteratedFDeriv ℂ (p.partSize i) M 0 (v ∘ p.emb i) = (m (cumulantBlock p i) : ℂ) :=
      single_iteratedFDeriv_exp_moment P X hX hExp ⟨p.emb i, (p.emb_strictMono i).injective⟩
    simp only [hB]
    change _ = ∏ I ∈ Finset.univ.image (cumulantBlock p), (m I : ℂ)
    rw [Finset.prod_image (cumulantBlock_injective p).injOn]
  simp only [term, singleCumulantPolynomial, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_prod]
  exact Equiv.sum_comp
    (Equiv.ofBijective cumulantUnordered ⟨cumulantUnordered_injective, cumulantUnordered_surjective⟩)
    (fun p => (-1 : ℂ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℂ) *
      ∏ I ∈ p.parts, (m I : ℂ))

end FPPFluctuations.Landscape.Single
