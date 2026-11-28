module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQCoefficientRankGates
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedBinaryTensorCoefficient
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalSpencerDoubleReadout

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQPositionRankGates

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedCoefficient OriginalOrderedTypePartition
open OriginalPositionListCoefficient FiniteSpencerPositionRank NormalizedQCoefficientRankGates
open OrderedSpencerLinear ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open scoped BigOperators

/-- These are DERIVED conclusions, never representation or induction premises.
The original physical spin ranks, independent scalar factors and arities remain. -/
def NativeConditions {a b : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (R t : ℕ) (c : Fin 2) : Prop :=
  0 < t ∧ t < R ∧ recordType (outer v) = .inr (t, c) ∧
  leftValence (outer v) = (if c = 0 then t + 4 else t) ∧
  rightValence (outer v) = (if c = 0 then t else t + 4) ∧
  2 ≤ a + 1 ∧ 2 ≤ b ∧
  ((∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) +
    4 * (∑ i, scalarWeight (outer i)) = 2 * R + 6) ∧
  ((∑ i, leftValence (inner i)) + (∑ i, rightValence (inner i)) +
    4 * (∑ i, scalarWeight (inner i)) = 2 * t + 6) ∧
  (∀ i j c, recordType (outer i) = .inr (j, c) → j < R) ∧
  (∀ i j c, recordType (inner i) = .inr (j, c) → j < t)

theorem stage_generator (N t : ℕ) (cd : Index) (q : ProjectionRow t) (ht : t ≤ N) :
    recursiveGenerator (NormalizedSpencerCore.stage N) cd (.inr ⟨t, q⟩) =
      NormalizedSpencerCore.recursiveWord cd t q :=
  NormalizedSpencerCore.stage_diagonal N t cd q ht

private theorem selected_valences (z : RecordVariable) (t : ℕ) (c : Fin 2)
    (h : recordType z = .inr (t, c)) :
    leftValence z = (if c = 0 then t + 4 else t) ∧
      rightValence z = (if c = 0 then t else t + 4) := by
  rcases z with u | ⟨j, e, k⟩
  · cases h
  · have he : (j, e) = (t, c) := Sum.inr.inj h
    have hj : j = t := congrArg Prod.fst he
    subst j
    have hc : e = c := congrArg Prod.snd he
    subst e
    exact ⟨rfl, rfl⟩

/-- Nonzero position observation implies a genuine nonzero outer/inner word
coefficient pair. The normalized native gates are then proved on that pair;
no cancellation-free expansion, prior nonzero pair or span witness is assumed. -/
theorem position_gates {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (R N : ℕ) (hN : R ≤ N) (row : ProjectionRow R) (ab cd : Index)
    (F : List RecordVariable → M)
    (h : wordMoment (positionPart outer inner v
      (recursiveGenerator (NormalizedSpencerCore.stage N) cd)
      (NormalizedSpencerCore.recursiveWord ab R row)) F ≠ 0) :
    ∃ t c, NativeConditions outer inner v R t c := by
  obtain ⟨s, u, ho, hi⟩ := position_nonzero_word_pair outer inner v _ _ F h
  have hg := normalized_word_gates outer R row ab s ho
  generalize hz : componentVariable (outer v) (s v) = z at hi
  rcases z with x | ⟨t, q⟩
  · cases x
    exact (hi rfl).elim
  · have htype : recordType (outer v) = .inr (t, q.1) :=
      (recordType_componentVariable (outer v) (s v)).symm.trans (congrArg recordType hz)
    have hlow := hg.2.2.2 v t q.1 htype
    rw [stage_generator N t cd q (by omega)] at hi
    have hin := normalized_word_gates inner t q cd u hi
    obtain ⟨hp, hq⟩ := selected_valences (outer v) t q.1 htype
    exact ⟨t, q.1, hin.1, hlow, htype, hp, hq, hg.2.1, hin.2.1,
      hg.2.2.1, hin.2.2.1, hg.2.2.2, hin.2.2.2⟩

/-- Original paper indexing: selected nonlinear order0<t<=r-2 and the
outer physical valence bound follow from the SAME nonzero contribution. -/
theorem paper_position_gates {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (r N : ℕ) (hN : r - 1 ≤ N)
    (row : ProjectionRow (r - 1)) (ab cd : Index) (F : List RecordVariable → M)
    (h : wordMoment (positionPart outer inner v
      (recursiveGenerator (NormalizedSpencerCore.stage N) cd)
      (NormalizedSpencerCore.recursiveWord ab (r - 1) row)) F ≠ 0) :
    ∃ t c, NativeConditions outer inner v (r - 1) t c ∧ t ≤ r - 2 ∧
      ((∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤ 2 * r + 4) := by
  obtain ⟨t, c, hg⟩ := position_gates outer inner v (r - 1) N hN row ab cd F h
  have info := hg
  rcases info with ⟨ht, hlt, _, _, _, _, _, hout, _, _, _⟩
  exact ⟨t, c, hg, by omega, by omega⟩

/-- ANY actual linear image retains a genuine contributing coordinate.
This includes the unchanged original finite Spencer coordinate map. -/
theorem linear_position_gates {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (R : ℕ) (N : ι → ℕ) (hN : ∀ i, R ≤ N i)
    (row : ι → ProjectionRow R) (ab cd : ι → Index)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] M)
    (h : L (fun i => wordMoment (positionPart outer inner v
      (recursiveGenerator (NormalizedSpencerCore.stage (N i)) (cd i))
      (NormalizedSpencerCore.recursiveWord (ab i) R (row i))) F) ≠ 0) :
    ∃ t c, NativeConditions outer inner v R t c := by
  obtain ⟨i, hi⟩ := linear_nonzero_coordinate L _ h
  exact position_gates outer inner v R (N i) (hN i) (row i) (ab i) (cd i) F hi

theorem positive_full_position_gates {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (R N : ℕ) (hN : R ≤ N) (ab cd : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : orderedCoefficient z (R + 4) R (fun k => positionPart outer inner v
      (recursiveGenerator (NormalizedSpencerCore.stage N) cd)
      (NormalizedSpencerCore.recursiveWord ab R (0, k))) V ≠ 0) :
    ∃ t c, NativeConditions outer inner v R t c := by
  obtain ⟨k, s, hs⟩ := ordered_nonzero_word z (R + 4) R _ V h
  apply position_gates outer inner v R N hN (0, k) ab cd
    (fun w => if w = componentWord z s then (1 : ℂ) else 0)
  rw [wordMoment_indicator]
  exact hs

theorem negative_full_position_gates {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (R N : ℕ) (hN : R ≤ N) (ab cd : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : orderedCoefficient z R (R + 4) (fun k => positionPart outer inner v
      (recursiveGenerator (NormalizedSpencerCore.stage N) cd)
      (NormalizedSpencerCore.recursiveWord ab R (1, (k.2, k.1)))) V ≠ 0) :
    ∃ t c, NativeConditions outer inner v R t c := by
  obtain ⟨k, s, hs⟩ := ordered_nonzero_word z R (R + 4) _ V h
  apply position_gates outer inner v R N hN (1, (k.2, k.1)) ab cd
    (fun w => if w = componentWord z s then (1 : ℂ) else 0)
  rw [wordMoment_indicator]
  exact hs

/-- Actual original full position coefficient source in physical source order.
The first outer direction labels Q and the second labels its derivative. -/
def positivePositionSource {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (R N : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab cd : Index) : MixedInput ℂ (R + 4) R :=
  orderedCoefficient z (R + 4) R (fun k => positionPart outer inner v
    (recursiveGenerator (NormalizedSpencerCore.stage N) cd)
    (NormalizedSpencerCore.recursiveWord ab R (0, k))) V

def negativePositionSource {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (R N : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab cd : Index) : MixedInput ℂ R (R + 4) :=
  orderedCoefficient z R (R + 4) (fun k => positionPart outer inner v
    (recursiveGenerator (NormalizedSpencerCore.stage N) cd)
    (NormalizedSpencerCore.recursiveWord ab R (1, (k.2, k.1)))) V

private theorem nonzero_outer_component (n m : ℕ) (F : Index → MixedInput ℂ n m)
    (h : F ≠ 0) : ∃ (ab : Index), ∃ (k : Coordinates n m),
      mixedComponent ℂ n m k.1 k.2 (F ab) ≠ 0 := by
  classical
  by_contra hn
  apply h
  funext ab
  apply mixedComponent_ext ℂ
  intro i j
  have hz : mixedComponent ℂ n m i j (F ab) = 0 := by
    by_contra he
    exact hn ⟨ab, (i, j), he⟩
  exact hz.trans (mixedComponent ℂ n m i j).map_zero.symm

/-- Nonzero ACTUAL M J* image, all independent full occurrence inputs.
No separately nonzero raw source, outer coefficient or inner coefficient is assumed. -/
theorem positive_actual_Spencer_gates {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (R N : ℕ) (hN : R ≤ N)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : MInput (R + 4) R (JAdjointInput (R + 4) R
      (doubleReadout (R + 4) R (positivePositionSource outer inner v z R N V))) ≠ 0) :
    ∃ t c, NativeConditions outer inner v R t c := by
  obtain ⟨ab, k, hk⟩ := nonzero_outer_component (R + 4 + 1) (R + 1) _ h
  let F := OrderedBinaryTensorCoefficient.componentWordRead z V
  let f := fun s : SourceCoordinates (R + 4) R => wordMoment
    (positionPart outer inner v (recursiveGenerator (NormalizedSpencerCore.stage N) s.2.1)
      (NormalizedSpencerCore.recursiveWord s.1 R (0, s.2.2))) F
  have he : (fun s : SourceCoordinates (R + 4) R => mixedComponent ℂ (R + 4) R
      s.2.2.1 s.2.2.2 (positivePositionSource outer inner v z R N V s.1 s.2.1)) = f := by
    funext s
    exact OrderedBinaryTensorCoefficient.orderedCoefficient_component_read z (R + 4) R _ V
      s.2.2.1 s.2.2.2
  have hl : spencerLinear (R + 4) R f (ab, k) ≠ 0 := by
    rw [← he, spencerLinear_actual]
    exact hk
  let L : (SourceCoordinates (R + 4) R → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (ab, k)).comp (spencerLinear (R + 4) R)
  exact linear_position_gates outer inner v R (fun _ : SourceCoordinates (R + 4) R => N) (fun _ => hN)
    (fun s => (0, s.2.2)) (fun s => s.1) (fun s => s.2.1) F L hl

theorem negative_actual_Spencer_gates {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (R N : ℕ) (hN : R ≤ N)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : MInput R (R + 4) (JAdjointInput R (R + 4)
      (doubleReadout R (R + 4) (negativePositionSource outer inner v z R N V))) ≠ 0) :
    ∃ t c, NativeConditions outer inner v R t c := by
  obtain ⟨ab, k, hk⟩ := nonzero_outer_component (R + 1) (R + 4 + 1) _ h
  let F := OrderedBinaryTensorCoefficient.componentWordRead z V
  let f := fun s : SourceCoordinates R (R + 4) => wordMoment
    (positionPart outer inner v (recursiveGenerator (NormalizedSpencerCore.stage N) s.2.1)
      (NormalizedSpencerCore.recursiveWord s.1 R (1, (s.2.2.2, s.2.2.1)))) F
  have he : (fun s : SourceCoordinates R (R + 4) => mixedComponent ℂ R (R + 4)
      s.2.2.1 s.2.2.2 (negativePositionSource outer inner v z R N V s.1 s.2.1)) = f := by
    funext s
    exact OrderedBinaryTensorCoefficient.orderedCoefficient_component_read z R (R + 4) _ V
      s.2.2.1 s.2.2.2
  have hl : spencerLinear R (R + 4) f (ab, k) ≠ 0 := by
    rw [← he, spencerLinear_actual]
    exact hk
  let L : (SourceCoordinates R (R + 4) → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (ab, k)).comp (spencerLinear R (R + 4))
  exact linear_position_gates outer inner v R (fun _ : SourceCoordinates R (R + 4) => N) (fun _ => hN)
    (fun s => (1, (s.2.2.2, s.2.2.1))) (fun s => s.1) (fun s => s.2.1) F L hl

end ProjectiveTwistorEinsteinGerms.NormalizedQPositionRankGates
end
