module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalOrderedTypePartition

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient
open scoped BigOperators

/-- Only component counts are forgotten. Original record order, chirality
and the independent zero-spin scalar are retained. -/
abbrev RecordType := Unit ⊕ (ℕ × Fin 2)

def recordType : RecordVariable → RecordType
  | .inl _ => .inl ()
  | .inr ⟨r, c, _⟩ => .inr (r, c)

theorem recordType_componentVariable (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    recordType (componentVariable z s) = recordType z := by
  rcases z with u | ⟨r, c, k⟩
  · rfl
  · fin_cases c <;> rfl

/-- All original components of EXACTLY this record type, with the native
negative physical component-count swap. There is no purity assumption. -/
theorem componentVariable_fibre_iff (z x : RecordVariable) :
    (∃ s : Fin (leftValence z + 1) × Fin (rightValence z + 1),
      componentVariable z s = x) ↔ recordType x = recordType z := by
  constructor
  · rintro ⟨s, rfl⟩
    exact recordType_componentVariable z s
  · intro h
    rcases z with u | ⟨r, c, k⟩
    · cases u
      rcases x with v | ⟨j, d, l⟩
      · cases v
        exact ⟨(0, 0), rfl⟩
      · cases h
    · rcases x with v | ⟨j, d, l⟩
      · cases h
      · have he : (j, d) = (r, c) := Sum.inr.inj h
        have hj : j = r := congrArg Prod.fst he
        subst j
        have hd : d = c := congrArg Prod.snd he
        subst d
        fin_cases c
        · exact ⟨(l.1, l.2), rfl⟩
        · exact ⟨(l.2, l.1), rfl⟩

def typeWord (w : List RecordVariable) : List RecordType := w.map recordType

theorem componentWord_typeWord {a : ℕ} (z : Fin a → RecordVariable)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)) :
    typeWord (componentWord z s) = List.ofFn (fun i => recordType (z i)) := by
  simp only [typeWord, componentWord, List.map_ofFn, Function.comp_def,
    recordType_componentVariable]

/-- A literal word belongs to the component family iff its ORIGINAL
ordered input types agree. Length, repeated labels, scalar occurrences
and both chiralities are included, without sorting or symmetrizing. -/
theorem componentWord_fibre_iff {a : ℕ} (z : Fin a → RecordVariable)
    (w : List RecordVariable) :
    (∃ s, componentWord z s = w) ↔
      typeWord w = List.ofFn (fun i => recordType (z i)) := by
  constructor
  · rintro ⟨s, rfl⟩
    exact componentWord_typeWord z s
  · intro h
    have hlen : w.length = a := by
      have he := congrArg List.length h
      simpa only [typeWord, List.length_map, List.length_ofFn] using he
    subst a
    have hmap : List.ofFn (fun i : Fin w.length => recordType (w.get i)) = typeWord w := by
      simpa only [typeWord, List.map_ofFn, Function.comp_def] using
        congrArg (List.map recordType) (List.ofFn_get w)
    have he := List.ofFn_injective (hmap.trans h)
    have hex (i : Fin w.length) :
        ∃ s : Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1),
          componentVariable (z i) s = w.get i :=
      (componentVariable_fibre_iff (z i) (w.get i)).mpr (congrFun he i)
    choose s hs using hex
    refine ⟨s, ?_⟩
    calc
      componentWord z s = List.ofFn (fun i : Fin w.length => w.get i) :=
        congrArg List.ofFn (funext hs)
      _ = w := List.ofFn_get w

/-- The literal original subLIST in one ordered record-type fibre.
Filtering retains all coefficients, signs, zeros and duplicate terms. -/
def typedPart (v : List RecordType) (P : Expansion RecordVariable) :
    Expansion RecordVariable := by
  classical
  exact P.filter (fun t => decide (typeWord t.2 = v))

/-- The previously constructed full tensor coefficient selects exactly
this original type fibre; no component-count or factorial factor occurs. -/
theorem selectedWords_eq_typedPart {a : ℕ} (z : Fin a → RecordVariable)
    (P : Expansion RecordVariable) :
    selectedWords (componentWord z) P =
      typedPart (List.ofFn (fun i => recordType (z i))) P := by
  classical
  unfold selectedWords typedPart
  apply List.filter_congr
  intro t _
  simp only [componentWord_fibre_iff]

def typeSupport (P : Expansion RecordVariable) : Finset (List RecordType) := by
  classical
  exact (P.map (fun t => typeWord t.2)).toFinset

private theorem sum_parts_of_cover {M : Type*} [AddCommMonoid M]
    (S : Finset (List RecordType)) (P : Expansion RecordVariable)
    (F : (ℂ × List RecordVariable) → M)
    (hcover : ∀ t ∈ P, typeWord t.2 ∈ S) :
    (∑ v ∈ S, ((typedPart v P).map F).sum) = (P.map F).sum := by
  classical
  revert hcover
  induction P with
  | nil => intro _; simp [typedPart]
  | cons t P ih =>
    intro hcover
    have ht : typeWord t.2 ∈ S := hcover t List.mem_cons_self
    have htail := ih (fun u hu => hcover u (List.mem_cons_of_mem t hu))
    have hstep (v : List RecordType) :
        ((typedPart v (t :: P)).map F).sum =
          (if typeWord t.2 = v then F t else 0) + ((typedPart v P).map F).sum := by
      by_cases h : typeWord t.2 = v <;> simp [typedPart, h]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, htail]
    have hhead : (∑ v ∈ S, if typeWord t.2 = v then F t else 0) = F t := by
      simp [eq_comm, ht]
    rw [hhead]
    rfl

/-- Exact finite type partition for ANY additive observation. Duplicate
term occurrences remain counted separately. It is valid before any norm
or mass estimate and assumes no cancellation or diagram-span witness. -/
theorem sum_typedParts {M : Type*} [AddCommMonoid M]
    (P : Expansion RecordVariable) (F : (ℂ × List RecordVariable) → M) :
    (∑ v ∈ typeSupport P, ((typedPart v P).map F).sum) = (P.map F).sum := by
  classical
  apply sum_parts_of_cover
  intro t ht
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- Exact original full tensor coefficient readback on its type subLIST.
The independent Lambda input and negative original count swap are unchanged. -/
theorem orderedCoefficient_typedPart_component {a : ℕ} (z : Fin a → RecordVariable)
    (n m : ℕ) (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (U : FreeLists ℂ) (Λ : ℂ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j
        (orderedCoefficient z n m P (fun h => originalInput U Λ (z h))) =
      evaluate (recordAssignment U Λ)
        (typedPart (List.ofFn (fun h => recordType (z h))) (P (i, j))) := by
  rw [orderedCoefficient_original_component, selectedWords_eq_typedPart]

end ProjectiveTwistorEinsteinGerms.OriginalOrderedTypePartition
end
