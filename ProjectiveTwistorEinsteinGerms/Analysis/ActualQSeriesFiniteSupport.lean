module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualAnalyticQSeries
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordOriginalField

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualQSeriesFiniteSupport

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalRecordPolynomialIdentities OrderedSpencerLinear
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedOriginalReconstruction NormalizedQGroupedPaperExpansion
open ActualGroupedAnalyticRecordSpace ActualAnalyticQSeries ActualRecordOriginalField
open scoped BigOperators ENNReal

def wordOfIndex (p : TermIndex) : List ℕ := List.ofFn p.2

theorem word_tuple (p : TermIndex) :
    List.equivSigmaTuple (wordOfIndex p) = (⟨p.1 + 2,p.2⟩ : Σ d : ℕ, Fin d → ℕ) :=
  List.equivSigmaTuple.apply_symm_apply ⟨p.1 + 2,p.2⟩

theorem wordOfIndex_injective : Function.Injective wordOfIndex := by
  rintro ⟨n,j⟩ ⟨m,k⟩ h
  have hn : n = m := by
    have hl := congrArg List.length h
    simp only [wordOfIndex,List.length_ofFn] at hl
    omega
  subst m
  have hj : j = k := List.ofFn_injective h
  subst k
  rfl

theorem index_exists (v : List ℕ) (hv : 2 ≤ v.length) : ∃ p : TermIndex, wordOfIndex p = v := by
  revert hv
  induction v using List.ofFnRec with
  | h d j =>
      intro hd
      have hd' : 2 ≤ d := by simpa only [List.length_ofFn] using hd
      obtain ⟨n,rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2,by omega⟩
      exact ⟨⟨n,j⟩,rfl⟩

def tupleCoefficient (r : ℕ) (F : Family) (a : EuclideanSpace ℂ Index)
    (q : Σ d : ℕ, Fin d → ℕ) : GroupedInput r :=
  groupedCoefficient q.2 r a (fun i => F (q.2 i))

def listCoefficient (r : ℕ) (F : Family) (a : EuclideanSpace ℂ Index) (v : List ℕ) : GroupedInput r :=
  tupleCoefficient r F a (List.equivSigmaTuple v)

theorem listCoefficient_index (r : ℕ) (F : Family) (a : EuclideanSpace ℂ Index) (p : TermIndex) :
    listCoefficient r F a (wordOfIndex p) = groupedCoefficient p.2 r a (fun i => F (p.2 i)) := by
  unfold listCoefficient
  rw [word_tuple]
  rfl

theorem index_correct_orders (r : ℕ) (p : TermIndex) :
    CorrectOrders r (wordOfIndex p) ↔ predecessor p + 1 = r := by
  have hs : (∑ i : Fin (wordOfIndex p).length, (wordOfIndex p).get i) = ∑ i, p.2 i :=
    congrArg (fun q : Σ d : ℕ, Fin d → ℕ => ∑ i, q.2 i) (word_tuple p)
  have hl : (wordOfIndex p).length = p.1 + 2 := List.length_ofFn
  unfold CorrectOrders
  rw [hs,hl]
  unfold predecessor
  omega

theorem groupedCoefficient_bad_orders {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hb : d < 2 ∨ (∑ i, j i) + 2 * d ≠ r + 3) (a : EuclideanSpace ℂ Index)
    (V : ∀ i, GroupedInput (j i)) : groupedCoefficient j r a V = 0 := by
  rw [groupedCoefficient_apply,positive_bad_orders_zero j r hb,negative_bad_orders_zero j r hb]
  simp [pairInput]

/-- Zero outside the ORIGINAL finite polynomial source support,on the
same physical family,without assuming an independent-coefficient equality. -/
theorem coefficient_not_in_paper {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (F : Family) (a : EuclideanSpace ℂ Index) (hn : List.ofFn j ∉ paperSupport r) :
    groupedCoefficient j r a (fun i => F (j i)) = 0 := by
  classical
  by_cases hc : CorrectOrders r (List.ofFn j)
  · have hall : List.ofFn j ∉ allOrderSupport r := by
      intro h
      exact hn (Finset.mem_filter.mpr ⟨h,hc⟩)
    have hp (b : Index) : positiveGroupedMap j r (fun i => F (j i)) b = 0 := by
      apply mixedComponent_ext ℂ
      intro i k
      rw [map_zero]
      have h := positive_order_part j r b (freeFields F) (scalarField F) (i,k)
      simp only [originalGrouped_family] at h
      have hz : List.ofFn j ∉ orderSupport (NormalizedSpencerCore.recursiveWord b r (0,(i,k))) :=
        fun hv => hall (source_support_subset r b (0,(i,k)) hv)
      rw [orderPart_nil_of_not_mem _ _ hz] at h
      simpa only [evaluate,List.map_nil,List.sum_nil] using h
    have hm (b : Index) : negativeGroupedMap j r (fun i => F (j i)) b = 0 := by
      apply mixedComponent_ext ℂ
      intro i k
      rw [map_zero]
      have h := negative_order_part j r b (freeFields F) (scalarField F) (i,k)
      simp only [originalGrouped_family] at h
      have hz : List.ofFn j ∉ orderSupport (NormalizedSpencerCore.recursiveWord b r (1,(k,i))) :=
        fun hv => hall (source_support_subset r b (1,(k,i)) hv)
      rw [orderPart_nil_of_not_mem _ _ hz] at h
      simpa only [evaluate,List.map_nil,List.sum_nil] using h
    rw [groupedCoefficient_apply]
    simp [hp,hm,pairInput]
  · have hb := bad_of_not_correct r (List.ofFn j) hc
    have hs : (∑ i : Fin (List.ofFn j).length, (List.ofFn j).get i) = ∑ i, j i :=
      congrArg (fun q : Σ d : ℕ, Fin d → ℕ => ∑ i, q.2 i)
        (List.equivSigmaTuple.apply_symm_apply (⟨d,j⟩ : Σ d : ℕ, Fin d → ℕ))
    rw [hs,List.length_ofFn] at hb
    exact groupedCoefficient_bad_orders j r hb a _

theorem listCoefficient_index_not_mem (r : ℕ) (F : Family) (a : EuclideanSpace ℂ Index)
    (p : TermIndex) (hp : wordOfIndex p ∉ paperSupport r) :
    listCoefficient r F a (wordOfIndex p) = 0 := by
  rw [listCoefficient_index]
  exact coefficient_not_in_paper p.2 r F a hp

def indexOfWord (v : List ℕ) (hv : 2 ≤ v.length) : TermIndex := Classical.choose (index_exists v hv)

theorem wordOf_indexOfWord (v : List ℕ) (hv : 2 ≤ v.length) :
    wordOfIndex (indexOfWord v hv) = v := Classical.choose_spec (index_exists v hv)

def indexSupport (r : ℕ) : Finset TermIndex := by
  classical
  exact (paperSupport r).attach.image
    (fun v => indexOfWord v.val (paperSupport_orders r v.val v.prop).1)

theorem mem_indexSupport (r : ℕ) (p : TermIndex) : p ∈ indexSupport r ↔ wordOfIndex p ∈ paperSupport r := by
  classical
  constructor
  · intro h
    obtain ⟨v,_hv,hp⟩ := Finset.mem_image.mp h
    rw [← hp,wordOf_indexOfWord]
    exact v.prop
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨⟨wordOfIndex p,h⟩,Finset.mem_attach _ _,?_⟩
    exact wordOfIndex_injective (wordOf_indexOfWord _ _)

theorem sum_indexSupport {M : Type*} [AddCommMonoid M] (r : ℕ) (f : List ℕ → M) :
    (∑ p ∈ indexSupport r, f (wordOfIndex p)) = ∑ v ∈ paperSupport r, f v := by
  classical
  apply Finset.sum_bij (fun p _ => wordOfIndex p)
  · intro p hp
    exact (mem_indexSupport r p).mp hp
  · intro p hp q hq h
    exact wordOfIndex_injective h
  · intro v hv
    obtain ⟨p,hp⟩ := index_exists v (paperSupport_orders r v hv).1
    refine ⟨p,(mem_indexSupport r p).mpr ?_,hp⟩
    rw [hp]
    exact hv
  · intro p hp
    rfl

theorem listCoefficient_sum_originalField (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (r : ℕ) :
    (∑ v ∈ paperSupport r, listCoefficient r (toFamily R X) a v) = originalField R X a r := by
  exact originalField_finite_expansion R X a r

/-- Reading the actual rank-placed series piece gives the same fixed-rank
coefficient. Wrong output ranks vanish by ORIGINAL degree/weight support. -/
theorem encoded_piece (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (p : TermIndex) :
    encoded s (coefficientPiece s R X a p) r =
      (weight s r : ℂ) • fiberEquiv r (listCoefficient r (toFamily R X) a (wordOfIndex p)) := by
  classical
  by_cases hr : predecessor p + 1 = r
  · subst r
    rw [listCoefficient_index]
    exact lp.single_apply_self _ _ _
  · have hbad : ¬ CorrectOrders r (wordOfIndex p) := by
      simpa only [index_correct_orders] using hr
    have hb := bad_of_not_correct r (wordOfIndex p) hbad
    have hs : (∑ i : Fin (wordOfIndex p).length, (wordOfIndex p).get i) = ∑ i, p.2 i :=
      congrArg (fun q : Σ d : ℕ, Fin d → ℕ => ∑ i, q.2 i) (word_tuple p)
    rw [hs,show (wordOfIndex p).length = p.1 + 2 from List.length_ofFn] at hb
    rw [listCoefficient_index,groupedCoefficient_bad_orders p.2 r hb a,map_zero,smul_zero]
    exact lp.single_apply_ne _ _ _ (Ne.symm hr)

end ProjectiveTwistorEinsteinGerms.ActualQSeriesFiniteSupport
end
