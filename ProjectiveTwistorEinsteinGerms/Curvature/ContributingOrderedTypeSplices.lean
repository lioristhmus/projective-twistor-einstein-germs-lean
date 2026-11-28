module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedTypeSpliceAccounting
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedNonlinearFinalTypeTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContributingOrderedTypeSplices

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalPositionListCoefficient
open FiniteSpencerPositionRank NormalizedQCoefficientRankGates
open OriginalPositionSpencerTransfer NormalizedNativePositionTransfer
open NormalizedNonlinearFinalTypeTransfer OrderedTypeSpliceAccounting
open scoped BigOperators

abbrev TypePair (a b : ℕ) := (Fin (a + 1) → RecordType) × (Fin b → RecordType)

def typePair {a b : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) : TypePair a b :=
  (fun i => recordType (outer i), fun i => recordType (inner i))

/-- Activity is witnessed by an ACTUAL nonzero normalized inner word
coefficient on full component fibres. Representatives never restrict inputs. -/
def Contributes {a b d : ℕ} (z : Fin d → RecordVariable) (v : Fin (a + 1))
    (c : Fin 2) (T : TypePair a b) : Prop :=
  ∃ (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable),
    typePair outer inner = T ∧
    ∃ (t : ℕ) (q : ProjectionRow t) (ab : Index)
      (s : ∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1)),
      Matched outer inner v z ∧ recordType (outer v) = .inr (t, c) ∧
      wordCoefficient (NormalizedSpencerCore.recursiveWord ab t q) (componentWord inner s) ≠ 0

/-- At a fixed original position and intermediate chirality,there is at
most one contributing ordered type pair,even with repeated record labels. -/
theorem contributes_unique {a b d : ℕ} (z : Fin d → RecordVariable)
    (v : Fin (a + 1)) (c : Fin 2) (T T' : TypePair a b)
    (h : Contributes z v c T) (h' : Contributes z v c T') : T = T' := by
  obtain ⟨outer, inner, he, t, q, ab, s, hm, ht, hn⟩ := h
  obtain ⟨outer', inner', he', t', q', ab', s', hm', ht', hn'⟩ := h'
  obtain ⟨ho, hi, _⟩ := matched_rank_chirality_unique outer outer' inner inner' v z
    hm hm' t t' c ht ht' q q' ab ab' s s' hn hn'
  have hp : typePair outer inner = typePair outer' inner' :=
    Prod.ext (List.ofFn_injective ho) (List.ofFn_injective hi)
  exact he.symm.trans (hp.trans he')

def activeTypes {a b d : ℕ} (z : Fin d → RecordVariable)
    (v : Fin (a + 1)) (c : Fin 2) (S : Finset (TypePair a b)) : Finset (TypePair a b) := by
  classical
  exact S.filter (Contributes z v c)

theorem contributing_card_le_one {a b d : ℕ} (z : Fin d → RecordVariable)
    (v : Fin (a + 1)) (c : Fin 2) (S : Finset (TypePair a b)) :
    (activeTypes z v c S).card ≤ 1 := by
  classical
  change (S.filter (Contributes z v c)).card ≤ 1
  apply Finset.card_le_one.mpr
  intro T hT T' hT'
  exact contributes_unique z v c T T' (Finset.mem_filter.mp hT).2
    (Finset.mem_filter.mp hT').2

def activePositions {a b d : ℕ} (z : Fin d → RecordVariable)
    (S : Finset ((Fin (a + 1) × Fin 2) × TypePair a b)) :
    Finset ((Fin (a + 1) × Fin 2) × TypePair a b) := by
  classical
  exact S.filter (fun x => Contributes z x.1.1 x.1.2 x.2)

/-- The factor is exactly two intermediate chiralities times the number
of ORIGINAL outer positions. No extra type-support multiplicity is charged. -/
theorem contributing_card_le_positions {a b d : ℕ} (z : Fin d → RecordVariable)
    (S : Finset ((Fin (a + 1) × Fin 2) × TypePair a b)) :
    (activePositions z S).card ≤ 2 * (a + 1) := by
  classical
  let A := S.filter (fun x => Contributes z x.1.1 x.1.2 x.2)
  have hinj : Set.InjOn Prod.fst (A : Set ((Fin (a + 1) × Fin 2) × TypePair a b)) := by
    rintro ⟨⟨v, c⟩, T⟩ hT ⟨⟨v', c'⟩, T'⟩ hT' he
    change (v, c) = (v', c') at he
    cases he
    exact Prod.ext rfl (contributes_unique z v c T T'
      (Finset.mem_filter.mp hT).2 (Finset.mem_filter.mp hT').2)
  calc
    A.card = (A.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (a + 1) × Fin 2)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 2 * (a + 1) := by simp [Nat.mul_comm]

def activeBudget {a b d : ℕ} (z : Fin d → RecordVariable)
    (S : Finset ((Fin (a + 1) × Fin 2) × TypePair a b))
    (w : ((Fin (a + 1) × Fin 2) × TypePair a b) → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ S, if Contributes z x.1.1 x.1.2 x.2 then w x else 0

/-- A masked sum over actual contributing types has the same position
bound;zero contributions consume zero budget. -/
theorem contributing_sum_le_positions {a b d : ℕ} (z : Fin d → RecordVariable)
    (S : Finset ((Fin (a + 1) × Fin 2) × TypePair a b))
    (w : ((Fin (a + 1) × Fin 2) × TypePair a b) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ x ∈ S, Contributes z x.1.1 x.1.2 x.2 → w x ≤ C) :
    activeBudget z S w ≤ (2 * (a + 1) : ℕ) * C := by
  classical
  rw [activeBudget, ← Finset.sum_filter]
  calc
    _ ≤ ∑ _x ∈ S.filter (fun x => Contributes z x.1.1 x.1.2 x.2), C := by
      apply Finset.sum_le_sum
      intro x hx
      exact hw x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    _ = ((S.filter (fun x => Contributes z x.1.1 x.1.2 x.2)).card : ℝ) * C := by simp
    _ ≤ (2 * (a + 1) : ℕ) * C :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (contributing_card_le_positions z S)) hC

/-- Nonzero ACTUAL full positional source supplies its matched final
type,positive lower inner rank,and genuine inner word coefficient.
Neither a nonzero coefficient pair nor activity is an extra premise. -/
theorem source_nonzero_contributes {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (cd ab : Index)
    (hpos : normalizedPositionSource outer inner v z r N n m row V cd ab ≠ 0) :
    ∃ t c, recordType (outer v) = .inr (t, c) ∧ 0 < t ∧ t ≤ r - 2 ∧
      2 ≤ a + 1 ∧ 2 ≤ b ∧ Contributes z v c (typePair outer inner) := by
  classical
  have hm : Matched outer inner v z := by
    by_contra hn
    have hz : normalizedPositionSource outer inner v z r N n m row V = 0 :=
      positionSource_mismatched_zero outer inner v z
        (fun cd => recursiveGenerator (NormalizedSpencerCore.stage N) cd) n m
        (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) hn V
    exact hpos (congrFun (congrFun hz cd) ab)
  change orderedCoefficient z (n + 1) (m + 1) _ V ≠ 0 at hpos
  obtain ⟨k, sfinal, hs⟩ := ordered_nonzero_word z (n + 1) (m + 1) _ V hpos
  have hmoment : wordMoment (positionPart outer inner v
      (recursiveGenerator (NormalizedSpencerCore.stage N) cd)
      (NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)))
      (fun w => if w = componentWord z sfinal then (1 : ℂ) else 0) ≠ 0 := by
    rw [wordMoment_indicator]
    exact hs
  obtain ⟨s, u, ho, hi⟩ := position_nonzero_word_pair outer inner v _ _ _ hmoment
  have hg := normalized_word_gates outer (r - 1) (row k) ab s ho
  generalize hz : componentVariable (outer v) (s v) = x at hi
  rcases x with scalar | ⟨t, q⟩
  · cases scalar
    exact (hi rfl).elim
  · have ht : recordType (outer v) = .inr (t, q.1) :=
      (recordType_componentVariable (outer v) (s v)).symm.trans (congrArg recordType hz)
    have hlow := hg.2.2.2 v t q.1 ht
    rw [NormalizedQPositionRankGates.stage_generator N t cd q (by omega)] at hi
    have hin := normalized_word_gates inner t q cd u hi
    refine ⟨t, q.1, ht, hin.1, by omega, hg.2.1, hin.2.1, ?_⟩
    exact ⟨outer, inner, rfl, t, q, cd, u, hm, ht, hi⟩

theorem source_nonzero_contributes_at_chirality {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r t N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (cd ab : Index)
    (hpos : normalizedPositionSource outer inner v z r N n m row V cd ab ≠ 0) :
    Contributes z v c (typePair outer inner) := by
  obtain ⟨t', c', ht', _, _, _, _, hc⟩ :=
    source_nonzero_contributes outer inner v z r N n m hN row V cd ab hpos
  have he : (t', c') = (t, c) := Sum.inr.inj (ht'.symm.trans htype)
  have hchirality : c' = c := congrArg Prod.snd he
  exact hchirality ▸ hc

/-- Inactivity gives the ENTIRE actual source zero on ALL independent
full inputs,so the original nonlinear transfer may use its exact zero witness. -/
theorem source_zero_of_inactive {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r t N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (h : ¬ Contributes z v c (typePair outer inner)) :
    ∀ V, normalizedPositionSource outer inner v z r N n m row V = 0 := by
  intro V
  funext cd ab
  change normalizedPositionSource outer inner v z r N n m row V cd ab = 0
  by_contra hn
  exact h (source_nonzero_contributes_at_chirality outer inner v z r t N n m hN row
    c htype V cd ab hn)

theorem image_zero_of_inactive {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r t N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (h : ¬ Contributes z v c (typePair outer inner))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    normalizedImage outer inner v z r N n m row V = 0 :=
  normalizedImage_from_zero outer inner v z r N n m row V
    (source_zero_of_inactive outer inner v z r t N n m hN row c htype h V)

end ProjectiveTwistorEinsteinGerms.ContributingOrderedTypeSplices
end
