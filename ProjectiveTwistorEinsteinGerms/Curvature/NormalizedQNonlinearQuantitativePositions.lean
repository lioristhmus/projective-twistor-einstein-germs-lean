module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQActualLeadingBudget
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQRankPositionWitnesses

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQNonlinearQuantitativePositions

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition ActualABCAssembly ABCAtomicMass ActualContractionTensor
open OrderedTypeSpliceAccounting NormalizedQQuantitativePositionTransfers
open NormalizedQQuantitativeRankBases NormalizedQActualLeadingBudget
open NativeABCInsertionBound NormalizedNativePositionTransfer NormalizedNonlinearFinalTypeTransfer
open NormalizedQRankPositionWitnesses OrderedSpencerLinear RescaledAtomicMass
open scoped BigOperators

def K0 : ℝ := (2 : ℝ) ^ 24

theorem K0_pos : 0 < K0 := by unfold K0; positivity

/-- A genuine nonlinear source inherits the inner quantitative witness
from ordinary strong-rank IH. The ENTIRE zero-image alternative uses E=0.
No inner evaluation,mass,activity or independent nonzero-pair premise. -/
theorem exists_position_from_quantitative_IH {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (r t N : ℕ) (outerNegative : Bool) (hN : r - 1 ≤ N)
    (row : Coordinates (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1) →
      ProjectionRow (r - 1))
    (c : Fin 2) (htype : recordType (outer v) = .inr (t, c)) (hA : ∀ i, 0 ≤ A i)
    (IH : ∀ s < r, Bounded A s)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1)
      (fun k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) W = assemble B W ab)
    (hBbound : gamma (r - 1) B * factorialWeight outer / ((r - 1).factorial : ℝ) ≤
      A (a + 1) * ((r - 1 : ℕ) : ℝ)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V, assemble E V = normalizedImage outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V) ∧
      gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ (K0 / 4) * A (a + 1) * A b ∧
      ((∀ V, normalizedImage outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V = 0) → E = 0) := by
  classical
  by_cases hz : ∀ V, normalizedImage outer inner v z r N
      (outerLeft r outerNegative) (outerRight r outerNegative) row V = 0
  · refine ⟨0, ?_, ?_, fun _ => rfl⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (outerLeft r outerNegative + 1)
          (outerRight r outerNegative + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      exact hzero.trans (hz V).symm
    · rw [gamma_zero, zero_mul, zero_div]
      exact mul_nonneg (mul_nonneg (div_nonneg K0_pos.le (by norm_num)) (hA _)) (hA _)
  · obtain ⟨V, hV⟩ : ∃ V, normalizedImage outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V ≠ 0 := by
      by_contra hn
      apply hz
      intro V
      by_contra h
      exact hn ⟨V, h⟩
    have hsource : normalizedPositionSource outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V ≠ 0 := by
      intro hs
      exact hV (normalizedImage_from_zero outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V hs)
    obtain ⟨cd, ab, hpos⟩ : ∃ cd ab, normalizedPositionSource outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V cd ab ≠ 0 := by
      by_contra hn
      apply hsource
      funext cd ab
      by_contra h
      exact hn ⟨cd, ab, h⟩
    obtain ⟨hg, _hv⟩ := normalized_position_native_gates outer inner v z r t N
      (outerLeft r outerNegative) (outerRight r outerNegative) hN row c htype V cd ab hpos
    have hm : Matched outer inner v z := by
      by_contra hbad
      have hs : normalizedPositionSource outer inner v z r N
          (outerLeft r outerNegative) (outerRight r outerNegative) row V = 0 :=
        OriginalPositionSpencerTransfer.positionSource_mismatched_zero outer inner v z
          (fun cd => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd)
          (outerLeft r outerNegative) (outerRight r outerNegative)
          (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) hbad V
      exact hpos (congrFun (congrFun hs cd) ab)
    obtain ⟨innerNegative, hp, hq⟩ := selected_native_degrees (outer v) t c htype hg.1
    obtain ⟨C, hC, hCbound⟩ := exists_selected_record_stage_bound inner A (outer v) t N
      (innerLeft t innerNegative) (innerRight t innerNegative) c htype hg.1 (by omega)
      (IH t (by omega)) hp hq
    obtain ⟨E, he, _hmass, hgamma, _holdzero⟩ := exists_nonlinear_gamma_activity outer inner v z
      r t N (by omega) outerNegative innerNegative hN row c htype hp hq B C hB hC
    have hrawB := normalized_bound_to_mass_bound outer (r - 1) B
      (A (a + 1) * ((r - 1 : ℕ) : ℝ)) hBbound
    have hrawC := normalized_bound_to_mass_bound inner t C (A b * (t : ℝ)) hCbound
    refine ⟨E, he, ?_, fun h => (hz h).elim⟩
    exact normalized_nonlinear_term_le outer inner v z r t (by omega) c htype hm B C E
      K0 (A (a + 1)) (A b) K0_pos.le (hA _) (hA _)
      (by simpa only [K0] using hgamma) hrawB hrawC

end ProjectiveTwistorEinsteinGerms.NormalizedQNonlinearQuantitativePositions
end
