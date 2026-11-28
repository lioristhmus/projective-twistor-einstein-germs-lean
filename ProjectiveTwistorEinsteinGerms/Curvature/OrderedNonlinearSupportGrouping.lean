module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQActualLeadingBudget
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQCurvatureSourceBudget
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedNonlinearSupportGrouping

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalAllTypePositions OriginalLeadingFamilySpencer
open OriginalNonlinearPositiveRankPositions OriginalCommonCoordinateSpencer
open FiniteSpencerPositionRank NormalizedQCoefficientRankGates
open OrderedTypeSpliceAccounting NormalizedQDegreeWeight
open ContributingOrderedTypeSplices NormalizedNativePositionTransfer NormalizedNonlinearFinalTypeTransfer
open NormalizedQQuantitativePositionTransfers ActualABCAssembly ABCAtomicMass RescaledAtomicMass
open OrderedSpencerLinear
open scoped BigOperators

/-- Literal outer ordered list,original position,and inner ordered list. -/
abbrev SourceIndex := (u : List RecordType) × (_v : Fin u.length) × List RecordType

def selectedType (x : SourceIndex) : RecordType := x.1.getD x.2.1.val (.inl ())

def selectedChirality (x : SourceIndex) : Fin 2 :=
  match selectedType x with
  | .inl _ => 0
  | .inr (_, c) => c

/-- The outer arity gate is explicit and is DERIVED for actual sources.
It is not inferred from the inner-only nonzero word coefficient. -/
def Active {d : ℕ} (z : Fin d → RecordVariable) (x : SourceIndex) : Prop :=
  ∃ (a b : ℕ) (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (t : ℕ) (c : Fin 2) (q : ProjectionRow t) (ab : Index)
    (s : ∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1)),
    List.ofFn (fun i => recordType (outer i)) = x.1 ∧
    List.ofFn (fun i => recordType (inner i)) = x.2.2 ∧ v.val = x.2.1.val ∧
    2 ≤ a + 1 ∧ Matched outer inner v z ∧ recordType (outer v) = .inr (t, c) ∧
    wordCoefficient (NormalizedSpencerCore.recursiveWord ab t q) (componentWord inner s) ≠ 0

theorem selectedType_from_lists {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (x : SourceIndex)
    (hu : List.ofFn (fun i => recordType (outer i)) = x.1) (hv : v.val = x.2.1.val) :
    selectedType x = recordType (outer v) := by
  rw [selectedType, ← hv, ← hu]
  have hi : v.val < (List.ofFn (fun i => recordType (outer i))).length := by simpa using v.isLt
  rw [List.getD_eq_get (List.ofFn (fun i => recordType (outer i))) (.inl ()) ⟨v.val, hi⟩]
  change (List.ofFn (fun i => recordType (outer i)))[v.val]'hi = recordType (outer v)
  simp only [List.getElem_ofFn]

theorem selectedChirality_from_lists {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (x : SourceIndex)
    (hu : List.ofFn (fun i => recordType (outer i)) = x.1) (hv : v.val = x.2.1.val)
    (t : ℕ) (c : Fin 2) (ht : recordType (outer v) = .inr (t, c)) :
    selectedChirality x = c := by
  unfold selectedChirality
  rw [selectedType_from_lists outer v x hu hv, ht]

theorem active_degrees {d : ℕ} (z : Fin d → RecordVariable) (x : SourceIndex)
    (h : Active z x) : 2 ≤ x.1.length ∧ 2 ≤ x.2.2.length ∧
      x.2.2.length + x.1.length = d + 1 := by
  obtain ⟨a, b, outer, inner, v, t, c, q, ab, s, hu, hi, _hv, hf, hm, _ht, hn⟩ := h
  have ho : a + 1 = x.1.length := by simpa only [List.length_ofFn] using congrArg List.length hu
  have he : b = x.2.2.length := by simpa only [List.length_ofFn] using congrArg List.length hi
  have hd := matched_degree outer inner v z hm
  have hg := normalized_word_gates inner t q ab s hn
  omega

abbrev GroupKey := (_i : ℕ) × (ℕ × Fin 2)

def sourceKey (x : SourceIndex) : GroupKey :=
  ⟨x.2.2.length - 2, (x.2.1.val, selectedChirality x)⟩

def keySupport (d : ℕ) : Finset GroupKey := by
  classical
  exact (Finset.range (d - 2)).sigma
    (fun i => (Finset.range (d - i - 1)).product (Finset.univ : Finset (Fin 2)))

theorem active_key_mem {d : ℕ} (z : Fin d → RecordVariable) (x : SourceIndex)
    (h : Active z x) : sourceKey x ∈ keySupport d := by
  classical
  obtain ⟨hf, he, hd⟩ := active_degrees z x h
  have hv := x.2.1.isLt
  change (⟨x.2.2.length - 2, (x.2.1.val, selectedChirality x)⟩ : GroupKey) ∈
    (Finset.range (d - 2)).sigma
      (fun i => (Finset.range (d - i - 1)).product (Finset.univ : Finset (Fin 2)))
  refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
  · apply Finset.mem_range.mpr
    change x.2.2.length - 2 < d - 2
    omega
  · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    apply Finset.mem_range.mpr
    change x.2.1.val < d - (x.2.2.length - 2) - 1
    omega

/-- At a fixed final word,degree pair,original position and intermediate
chirality,the ACTUAL inner-word rank gate makes both ordered lists unique. -/
theorem active_key_injective {d : ℕ} (z : Fin d → RecordVariable) (x y : SourceIndex)
    (hx : Active z x) (hy : Active z y) (hk : sourceKey x = sourceKey y) : x = y := by
  rcases x with ⟨u, i, w⟩
  rcases y with ⟨u', i', w'⟩
  have gx := active_degrees z ⟨u, i, w⟩ hx
  have gy := active_degrees z ⟨u', i', w'⟩ hy
  dsimp only at gx gy
  have hdeg : w.length - 2 = w'.length - 2 := congrArg Sigma.fst hk
  have hpos : i.val = i'.val := congrArg (fun k : GroupKey => k.2.1) hk
  have hchir : selectedChirality ⟨u, i, w⟩ = selectedChirality ⟨u', i', w'⟩ :=
    congrArg (fun k : GroupKey => k.2.2) hk
  obtain ⟨a, b, outer, inner, v, t, c, q, ab, s, hu, hi, hv, _hf, hm, ht, hn⟩ := hx
  obtain ⟨a', b', outer', inner', v', t', c', q', ab', s', hu', hi', hv', _hf', hm', ht', hn'⟩ := hy
  have ho : a + 1 = u.length := by simpa only [List.length_ofFn] using congrArg List.length hu
  have ho' : a' + 1 = u'.length := by simpa only [List.length_ofFn] using congrArg List.length hu'
  have he : b = w.length := by simpa only [List.length_ofFn] using congrArg List.length hi
  have he' : b' = w'.length := by simpa only [List.length_ofFn] using congrArg List.length hi'
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  cases ha
  cases hb
  have hvv : v = v' := Fin.ext (hv.trans (hpos.trans hv'.symm))
  cases hvv
  have hc : c = c' :=
    (selectedChirality_from_lists outer v ⟨u, i, w⟩ hu hv t c ht).symm.trans
      (hchir.trans (selectedChirality_from_lists outer' v ⟨u', i', w'⟩ hu' hv' t' c' ht'))
  cases hc
  obtain ⟨hou, hin, _⟩ := matched_rank_chirality_unique outer outer' inner inner' v z
    hm hm' t t' c ht ht' q q' ab ab' s s' hn hn'
  have hU : u = u' := hu.symm.trans (hou.trans hu')
  have hW : w = w' := hi.symm.trans (hin.trans hi')
  cases hU
  cases hW
  have hii : i = i' := Fin.ext hpos
  cases hii
  rfl

def activeSource {d : ℕ} (z : Fin d → RecordVariable) (S : Finset SourceIndex) : Finset SourceIndex := by
  classical
  exact S.filter (Active z)

def degreeCost (A : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i : Fin (d - 2), ((d - i.val - 1 : ℕ) : ℝ) * A (i.val + 2) * A (d - i.val - 1)

def keyWeight (A : ℕ → ℝ) (d : ℕ) (K : ℝ) (k : GroupKey) : ℝ :=
  (K / 4) * A (d - k.1 - 1) * A (k.1 + 2)

theorem keyWeight_nonneg (A : ℕ → ℝ) (d : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ i, 0 ≤ A i) (k : GroupKey) : 0 ≤ keyWeight A d K k :=
  mul_nonneg (mul_nonneg (div_nonneg hK (by norm_num)) (hA _)) (hA _)

theorem active_keyWeight {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ) (K : ℝ)
    (x : SourceIndex) (h : Active z x) :
    keyWeight A d K (sourceKey x) = (K / 4) * A x.1.length * A x.2.2.length := by
  have hg := active_degrees z x h
  have he : x.2.2.length - 2 + 2 = x.2.2.length := by omega
  have hf : d - (x.2.2.length - 2) - 1 = x.1.length := by omega
  simp only [keyWeight, sourceKey, he, hf]

/-- The EXACT two-chirality and f-position count. No positions are
averaged and no ordered type/support multiplicity is added. -/
theorem sum_keyWeight (A : ℕ → ℝ) (d : ℕ) (K : ℝ) :
    (∑ k ∈ keySupport d, keyWeight A d K k) = (K / 2) * degreeCost A d := by
  classical
  rw [keySupport, Finset.sum_sigma]
  calc
    _ = ∑ i ∈ Finset.range (d - 2),
        (((d - i - 1) * 2 : ℕ) : ℝ) * ((K / 4) * A (d - i - 1) * A (i + 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [keyWeight, Finset.card_product]
    _ = (K / 2) * ∑ i ∈ Finset.range (d - 2),
        ((d - i - 1 : ℕ) : ℝ) * A (i + 2) * A (d - i - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    _ = (K / 2) * degreeCost A d := by rw [degreeCost, Finset.sum_range]

theorem active_weighted_sum_le {d : ℕ} (z : Fin d → RecordVariable)
    (S : Finset SourceIndex) (A : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hA : ∀ i, 0 ≤ A i)
    (w : SourceIndex → ℝ)
    (hw : ∀ x ∈ S, Active z x → w x ≤ (K / 4) * A x.1.length * A x.2.2.length) :
    (∑ x ∈ activeSource z S, w x) ≤ (K / 2) * degreeCost A d := by
  classical
  have hinj : Set.InjOn sourceKey (activeSource z S : Set SourceIndex) := by
    intro x hx y hy he
    exact active_key_injective z x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 he
  have hsub : (activeSource z S).image sourceKey ⊆ keySupport d := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact active_key_mem z x (Finset.mem_filter.mp hx).2
  calc
    _ ≤ ∑ x ∈ activeSource z S, keyWeight A d K (sourceKey x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [active_keyWeight z A K x (Finset.mem_filter.mp hx).2]
      exact hw x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    _ = ∑ k ∈ (activeSource z S).image sourceKey, keyWeight A d K k :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ keySupport d, keyWeight A d K k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => keyWeight_nonneg A d K hK hA k)
    _ = _ := sum_keyWeight A d K

/-- Exact original stage support at all source coordinates. -/
def sourceSupport (S : Finset (List RecordType)) (N n m : ℕ) : Finset SourceIndex := by
  classical
  exact S.sigma (fun u => (nonlinearPositions u).sigma (fun v =>
    familyInnerSupport (representativeWord u v)
      (fun s : SourceCoordinates (n + 1) (m + 1) =>
        OriginalGeneratorCoefficientSplit.recursiveGenerator (NormalizedSpencerCore.stage N) s.2.1)))

def sourceImage {d : ℕ} (z : Fin d → RecordVariable) (r N n m : ℕ)
    (row : Coordinates (n + 1) (m + 1) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    SourceIndex → (Index → MixedInput ℂ (n + 2) (m + 2))
  | ⟨[], v, _⟩ => Fin.elim0 v
  | ⟨w :: ws, v, u⟩ => normalizedImage (representativeWord (w :: ws)) (representativeWord u)
      v z r N n m row V

/-- Literal flattening of the existing recursiveTypeImage:all ordered
outer types,eligible original positions and common inner supports remain. -/
theorem sourceImage_sum {d : ℕ} (z : Fin d → RecordVariable) (r N n m : ℕ)
    (S : Finset (List RecordType))
    (row : Coordinates (n + 1) (m + 1) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    (∑ x ∈ sourceSupport S N n m, sourceImage z r N n m row V x) =
      ∑ u ∈ S, NormalizedQPositionTensorReassembly.recursiveTypeImage z N (n + 1) (m + 1)
        (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) V u := by
  classical
  rw [sourceSupport, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  cases u with
  | nil =>
      rw [Finset.sum_sigma]
      simp [nonlinearPositions, NormalizedQPositionTensorReassembly.recursiveTypeImage]
  | cons w ws =>
      rw [Finset.sum_sigma]
      rfl

/-- A nonzero ACTUAL positional source derives activity,including the
outer arity>=2 gate. No independently nonzero outer/inner pair is assumed. -/
theorem source_nonzero_active {d : ℕ} (z : Fin d → RecordVariable)
    (x : RecordType) (xs : List RecordType) (v : Fin (x :: xs).length)
    (w : List RecordType) (r N n m : ℕ)
    (hN : r - 1 ≤ N) (row : Coordinates (n + 1) (m + 1) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (cd ab : Index)
    (hn : normalizedPositionSource (representativeWord (x :: xs)) (representativeWord w) v z
      r N n m row V cd ab ≠ 0) : Active z ⟨x :: xs, v, w⟩ := by
  obtain ⟨t, c, _ht, _hpos, _hr, hf, _he, hc⟩ := source_nonzero_contributes
    (representativeWord (x :: xs)) (representativeWord w) v z r N n m hN row V cd ab hn
  obtain ⟨outer, inner, hp, t', q, ab', s, hm, ht', hi⟩ := hc
  have ho : (fun i => recordType (outer i)) =
      (fun i => recordType (representativeWord (x :: xs) i)) := congrArg Prod.fst hp
  have he : (fun i => recordType (inner i)) =
      (fun i => recordType (representativeWord w i)) := congrArg Prod.snd hp
  exact ⟨xs.length, w.length, outer, inner, v, t', c, q, ab', s,
    (congrArg List.ofFn ho).trans (representativeWord_types (x :: xs)),
    (congrArg List.ofFn he).trans (representativeWord_types w), rfl, hf, hm, ht', hi⟩

theorem sourceImage_zero_of_inactive {d : ℕ} (z : Fin d → RecordVariable) (r N n m : ℕ)
    (hN : r - 1 ≤ N) (row : Coordinates (n + 1) (m + 1) → ProjectionRow (r - 1))
    (x : SourceIndex) (hi : ¬ Active z x)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    sourceImage z r N n m row V x = 0 := by
  rcases x with ⟨u, v, w⟩
  cases u with
  | nil => exact Fin.elim0 v
  | cons x xs =>
      apply normalizedImage_from_zero (representativeWord (x :: xs)) (representativeWord w)
        v z r N n m row V
      funext cd ab
      change normalizedPositionSource (representativeWord (x :: xs)) (representativeWord w)
        v z r N n m row V cd ab = 0
      by_contra hn
      exact hi (source_nonzero_active z x xs v w r N n m hN row V cd ab hn)

theorem normalized_source_sum_le {d n m : ℕ} (z : Fin d → RecordVariable)
    (S : Finset SourceIndex)
    (E : SourceIndex → Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (r : ℕ) (A : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hA : ∀ i, 0 ≤ A i)
    (hzero : ∀ x ∈ S, ¬ Active z x → E x = 0)
    (hterm : ∀ x ∈ S, Active z x →
      gamma r (E x) * factorialWeight z / (r.factorial : ℝ) ≤
        (K / 4) * A x.1.length * A x.2.2.length) :
    gamma r (∑ x ∈ S, E x) * factorialWeight z / (r.factorial : ℝ) ≤
      (K / 2) * degreeCost A d := by
  classical
  have hz := (factorialWeight_pos z).le
  calc
    _ = gamma r (∑ x ∈ S, E x) * (factorialWeight z / (r.factorial : ℝ)) := by ring
    _ ≤ (∑ x ∈ S, gamma r (E x)) * (factorialWeight z / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (gamma_sum_le r S E) (by positivity)
    _ = ∑ x ∈ S, gamma r (E x) * factorialWeight z / (r.factorial : ℝ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x ∈ activeSource z S, gamma r (E x) * factorialWeight z / (r.factorial : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hn
      have hi : ¬ Active z x := by
        intro ha
        exact hn (Finset.mem_filter.mpr ⟨hx, ha⟩)
      rw [hzero x hx hi, gamma_zero, zero_mul, zero_div]
    _ ≤ (K / 2) * degreeCost A d :=
      active_weighted_sum_le z S A K hK hA
        (fun x => gamma r (E x) * factorialWeight z / (r.factorial : ℝ)) hterm

/-- One original ABC witness for the ENTIRE actual nonlinear support
sum,uniform before ALL independent full inputs. Per-position quantitative
witnesses remain explicit premises until the rank-IH application module. -/
theorem exists_actual_nonlinear_source_sum {d : ℕ} (z : Fin d → RecordVariable)
    (r N n m : ℕ) (S : Finset (List RecordType))
    (row : Coordinates (n + 1) (m + 1) → ProjectionRow (r - 1))
    (A : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hA : ∀ i, 0 ≤ A i)
    (h : ∀ x ∈ sourceSupport S N n m,
      ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
        (∀ V, assemble E V = sourceImage z r N n m row V x) ∧
        gamma r E * factorialWeight z / (r.factorial : ℝ) ≤
          (K / 4) * A x.1.length * A x.2.2.length ∧ (¬ Active z x → E = 0)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
      (∀ V, assemble E V = ∑ u ∈ S,
        NormalizedQPositionTensorReassembly.recursiveTypeImage z N (n + 1) (m + 1)
          (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) V u) ∧
      gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ (K / 2) * degreeCost A d := by
  classical
  have hall : ∀ x : SourceIndex,
      ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
        x ∈ sourceSupport S N n m →
          (∀ V, assemble E V = sourceImage z r N n m row V x) ∧
          gamma r E * factorialWeight z / (r.factorial : ℝ) ≤
            (K / 4) * A x.1.length * A x.2.2.length ∧ (¬ Active z x → E = 0) := by
    intro x
    by_cases hx : x ∈ sourceSupport S N n m
    · obtain ⟨E, he⟩ := h x hx
      exact ⟨E, fun _ => he⟩
    · exact ⟨0, fun hn => False.elim (hx hn)⟩
  choose E hE using hall
  refine ⟨∑ x ∈ sourceSupport S N n m, E x, ?_, ?_⟩
  · intro V
    refine (ABCAssemblyLinear.assemble_sum (sourceSupport S N n m) E V).trans ?_
    exact (Finset.sum_congr rfl (fun x hx => (hE x hx).1 V)).trans
      (sourceImage_sum z r N n m S row V)
  · exact normalized_source_sum_le z (sourceSupport S N n m) E r A K hK hA
      (fun x hx => (hE x hx).2.2) (fun x hx _ => (hE x hx).2.1)

end ProjectiveTwistorEinsteinGerms.OrderedNonlinearSupportGrouping
end
