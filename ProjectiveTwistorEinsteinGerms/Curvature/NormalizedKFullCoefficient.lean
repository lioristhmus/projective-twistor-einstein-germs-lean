module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedBinaryTensorCoefficient
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKIndependentAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedKFullCoefficient

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedCoefficient OrderedBinaryTensorCoefficient

/-- The existing original full-tensor coefficient construction, applied
to the curvature-first normalized LIST. No new coefficient notion. -/
def plusCoefficient {d : ℕ} (z : Fin d → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) : FreePlus ℂ r :=
  orderedCoefficient z (r + 4) r (fun k => NormalizedKWords.KWord a b r (0, k)) V

def minusCoefficient {d : ℕ} (z : Fin d → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) : FreeMinus ℂ r :=
  orderedCoefficient z r (r + 4)
    (fun k => NormalizedKWords.KWord a b r (1, (k.2, k.1))) V

/-- Exact two-occurrence map on EVERY independent full input, even at rank0. -/
theorem plus_binary_component (z : Fin 2 → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (i : Fin (r + 4 + 1)) (j : Fin (r + 1)) :
    mixedComponent ℂ (r + 4) r i j (plusCoefficient z a b r V) =
      NormalizedKCoefficients.KcoefficientMap a b r (0, (i, j))
        (componentRead (z 0) (V 0)) (componentRead (z 1) (V 1)) :=
  orderedCoefficient_binary_component z (r + 4) r _ V i j

/-- Physical component-count exchange is retained in negative chirality. -/
theorem minus_binary_component (z : Fin 2 → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (i : Fin (r + 1)) (j : Fin (r + 4 + 1)) :
    mixedComponent ℂ r (r + 4) i j (minusCoefficient z a b r V) =
      NormalizedKCoefficients.KcoefficientMap a b r (1, (j, i))
        (componentRead (z 0) (V 0)) (componentRead (z 1) (V 1)) :=
  orderedCoefficient_binary_component z r (r + 4) _ V i j

theorem plus_nonbinary_zero {d : ℕ} (z : Fin d → RecordVariable)
    (a b : Index) (r : ℕ) (hd : d ≠ 2)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    plusCoefficient z a b r V = 0 :=
  orderedCoefficient_nonbinary_zero z (r + 4) r _
    (fun k t ht hc => NormalizedKWords.KWord_term_length a b r (0, k) t ht hc) hd V

theorem minus_nonbinary_zero {d : ℕ} (z : Fin d → RecordVariable)
    (a b : Index) (r : ℕ) (hd : d ≠ 2)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    minusCoefficient z a b r V = 0 :=
  orderedCoefficient_nonbinary_zero z r (r + 4) _
    (fun k t ht hc => NormalizedKWords.KWord_term_length a b r (1, (k.2, k.1)) t ht hc) hd V

end ProjectiveTwistorEinsteinGerms.NormalizedKFullCoefficient
end
