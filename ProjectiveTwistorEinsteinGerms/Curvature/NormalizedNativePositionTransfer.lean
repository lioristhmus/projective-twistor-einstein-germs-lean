module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPositionSpencerTransfer
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQPositionRankGates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedNativePositionTransfer

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalWordTensorReadback OriginalFinalTypeCoefficient ActualContractionTensor
open ActualABCAssembly ABCAtomicMass NativeABCInsertionBound OriginalPositionSpencerTransfer
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open scoped BigOperators

/-- The normalized Q positional LIST source, read by the original ordered
coefficient on arbitrary independent full inputs of the final type word. -/
def normalizedPositionSource {a b c : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin c → RecordVariable)
    (r N n m : ℕ) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → Index → MixedInput ℂ (n + 1) (m + 1) :=
  positionSource outer inner v z
    (fun cd => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd)
    n m (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) V

/-- Native degree and physical valence follow from the same actual nonzero
positional coefficient; no separate nonzero outer/inner pair is assumed. -/
theorem normalized_position_native_gates {a b c : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin c → RecordVariable) (r t N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (cinner : Fin 2) (htype : recordType (outer v) = .inr (t, cinner))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (cd ab : Index)
    (hpos : normalizedPositionSource outer inner v z r N n m row V cd ab ≠ 0) :
    (0 < t ∧ t ≤ r - 2) ∧
      ((∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤ 2 * r + 4) := by
  classical
  have hex : ∃ k : Fin (n + 2) × Fin (m + 2),
      wordMoment (positionPart outer inner v
        (FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd)
        (NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)))
        (componentWordRead z V) ≠ 0 := by
    by_contra hn
    apply hpos
    apply mixedComponent_ext
    intro i j
    rw [map_zero]
    change mixedComponent ℂ (n + 1) (m + 1) i j
      (orderedCoefficient z (n + 1) (m + 1) (fun k => positionPart outer inner v
        (FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd)
        (NormalizedSpencerCore.recursiveWord ab (r - 1) (row k))) V) = 0
    rw [orderedCoefficient_component_read]
    by_contra hk
    exact hn ⟨(i, j), hk⟩
  obtain ⟨k, hk⟩ := hex
  obtain ⟨s, q, hg, htr, hout⟩ :=
    NormalizedQPositionRankGates.paper_position_gates outer inner v r N hN
      (row k) ab cd (componentWordRead z V) hk
  have hty : recordType (outer v) = .inr (s, q) := hg.2.2.1
  have he : (s, q) = (t, cinner) := Sum.inr.inj (hty.symm.trans htype)
  have ht : s = t := congrArg Prod.fst he
  subst s
  exact ⟨⟨hg.1, htr⟩, hout⟩

/-- Preserve the entire zero-source alternative on all independent full
inputs. Native gates are required only for a genuinely contributing source. -/
theorem zero_or_native_gates {a b c : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin c → RecordVariable) (r t N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (cinner : Fin 2) (htype : recordType (outer v) = .inr (t, cinner)) :
    (∀ V, normalizedPositionSource outer inner v z r N n m row V = 0) ∨
      ((0 < t ∧ t ≤ r - 2) ∧
        ((∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤ 2 * r + 4)) := by
  classical
  by_cases hz : ∀ V, normalizedPositionSource outer inner v z r N n m row V = 0
  · exact Or.inl hz
  · obtain ⟨V, hV⟩ : ∃ V, normalizedPositionSource outer inner v z r N n m row V ≠ 0 := by
      by_contra hn
      apply hz
      intro V
      by_contra h
      exact hn ⟨V, h⟩
    obtain ⟨cd, ab, hpos⟩ : ∃ cd ab,
        normalizedPositionSource outer inner v z r N n m row V cd ab ≠ 0 := by
      by_contra hn
      apply hV
      funext cd ab
      by_contra h
      exact hn ⟨cd, ab, h⟩
    exact Or.inr (normalized_position_native_gates outer inner v z r t N n m hN row
      cinner htype V cd ab hpos)

/-- Apply the accepted actual M/Jstar/tau transfer to the normalized
positional source. B,C are explicitly the prior-rank ABC evaluation hypotheses;
no representation or mass field is added to the original Q recursion.
The witness E precedes the quantifier over ALL independent final-word inputs. -/
theorem exists_eligible_position_transfer {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + b) → RecordVariable)
    (hfinal : ∀ i, recordType (InlineCoefficientTransport.wordAt v outer inner i) = recordType (z i))
    (r t N : ℕ) (outerNegative innerNegative : Bool) (hN : r - 1 ≤ N)
    (row : (Fin (outerLeft r outerNegative + 2) ×
      Fin (outerRight r outerNegative + 2)) → ProjectionRow (r - 1))
    (cinner : Fin 2) (htype : recordType (outer v) = .inr (t, cinner))
    (hp : leftValence (outer v) = innerLeft t innerNegative + 1)
    (hq : rightValence (outer v) = innerRight t innerNegative + 1)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (C : Blocks (fun i => leftValence (inner i)) (fun i => rightValence (inner i))
      (innerLeft t innerNegative) (innerRight t innerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1)
      (fun k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) W = assemble B W ab)
    (hC : ∀ cd W, orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
      (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
        (componentVariable (outer v) s)) W = castTensor hp.symm hq.symm (assemble C W cd))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (cd ab : Index)
    (hpos : normalizedPositionSource outer inner v z r N
      (outerLeft r outerNegative) (outerRight r outerNegative) row V cd ab ≠ 0) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ W, assemble E W =
        MInput (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
          (JAdjointInput (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
            (tau (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
              (OriginalUpperRowsTensorBridge.doubleReadout
                (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
                (normalizedPositionSource outer inner v z r N
                  (outerLeft r outerNegative) (outerRight r outerNegative) row W))))) ∧
      mass E ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C ∧
      mass E ≤ ((2 : ℝ) ^ 24 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C := by
  have hg := normalized_position_native_gates outer inner v z r t N
    (outerLeft r outerNegative) (outerRight r outerNegative) hN row cinner htype V cd ab hpos
  have hr : 2 ≤ r := by omega
  have hval : (∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤
      outerLeft r outerNegative + outerRight r outerNegative + 4 := by
    cases outerNegative with
    | false =>
        change (∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤
          (r + 2) + (r - 2) + 4
        omega
    | true =>
        change (∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤
          (r - 2) + (r + 2) + 4
        omega
  exact OriginalPositionSpencerTransfer.exists_native_position_transfer outer inner v z hfinal
    (fun cd => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd)
    r t outerNegative innerNegative
    (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) hp hq B C hB hC
    hval hg.1.1 hg.1.2

end ProjectiveTwistorEinsteinGerms.NormalizedNativePositionTransfer
end
