module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedTypePartition
public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalInsertionInline

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpecifiedCoefficientComposition

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient AtomicFreeFactorExtension DiagramBlockEmbedding
open OuterPairRepresentationCore InlineCoefficientTransport
open scoped BigOperators

/-- All unchanged ORIGINAL outer occurrences, in their relative order.
Equal record labels still occupy independent Fin positions. -/
def externalCoordinates {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1))
    (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1))
    (V : ∀ i : Fin a,
      MixedInput ℂ (leftValence (outer (v.succAbove i)))
        (rightValence (outer (v.succAbove i)))) : ℂ :=
  ∏ i : Fin a, mixedComponent ℂ (leftValence (outer (v.succAbove i)))
    (rightValence (outer (v.succAbove i))) (s (v.succAbove i)).1
      (s (v.succAbove i)).2 (V i)

/-- Literal original coordinate product splits at ONE specified position,
without symmetrizing occurrences or losing any spectator factor. -/
theorem coordinateProduct_insert {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1))
    (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1))
    (W : MixedInput ℂ (leftValence (outer v)) (rightValence (outer v)))
    (V : ∀ i : Fin a,
      MixedInput ℂ (leftValence (outer (v.succAbove i)))
        (rightValence (outer (v.succAbove i)))) :
    coordinateProduct outer s
        (insertFamily (fun i => leftValence (outer i))
          (fun i => rightValence (outer i)) v
          (leftValence (outer v)) (rightValence (outer v)) rfl rfl W V) =
      mixedComponent ℂ (leftValence (outer v)) (rightValence (outer v))
        (s v).1 (s v).2 W * externalCoordinates outer v s V := by
  change (∏ i : Fin (a + 1), mixedComponent ℂ (leftValence (outer i))
      (rightValence (outer i)) (s i).1 (s i).2
        (Fin.insertNth (α := fun h => MixedInput ℂ (leftValence (outer h))
          (rightValence (outer h))) v W V i)) =
    mixedComponent ℂ (leftValence (outer v)) (rightValence (outer v))
      (s v).1 (s v).2 W * ∏ i : Fin a,
        mixedComponent ℂ (leftValence (outer (v.succAbove i)))
          (rightValence (outer (v.succAbove i))) (s (v.succAbove i)).1
            (s (v.succAbove i)).2 (V i)
  rw [Fin.prod_univ_succAbove _ v]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Exact original full tensor coefficient composition. The inner output
component is the SAME component selected at v in the outer component word.
Both original finite coefficient sums are retained, without a factorial,
arity factor, purity condition or source/mass witness hypothesis. -/
theorem specified_coefficient_component {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (inner : Fin b → RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (D : (Fin (leftValence (outer v) + 1) × Fin (rightValence (outer v) + 1)) →
      Expansion RecordVariable)
    (Vext : ∀ i : Fin a,
      MixedInput ℂ (leftValence (outer (v.succAbove i)))
        (rightValence (outer (v.succAbove i))))
    (Vin : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i)))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j
        (orderedCoefficient outer n m P
          (insertFamily (fun h => leftValence (outer h))
            (fun h => rightValence (outer h)) v
            (leftValence (outer v)) (rightValence (outer v)) rfl rfl
            (orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v)) D Vin)
            Vext)) =
      ∑ s : (∀ h, Fin (leftValence (outer h) + 1) × Fin (rightValence (outer h) + 1)),
        ∑ t : (∀ h, Fin (leftValence (inner h) + 1) × Fin (rightValence (inner h) + 1)),
          wordCoefficient (P (i, j)) (componentWord outer s) *
            wordCoefficient (D (s v)) (componentWord inner t) *
              externalCoordinates outer v s Vext * coordinateProduct inner t Vin := by
  classical
  rw [orderedCoefficient_component]
  simp_rw [coordinateProduct_insert, orderedCoefficient_component,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The SAME contraction on every full input in the ORIGINAL inline
prefix/inner/suffix order, through the already proved inverse occurrence
transport. Repeated record labels never identify their occurrence inputs.
Whole native derive-LIST fibre summation and Q ABC induction remain open. -/
theorem original_inline_coefficient_component {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (inner : Fin b → RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (D : (Fin (leftValence (outer v) + 1) × Fin (rightValence (outer v) + 1)) →
      Expansion RecordVariable)
    (V : ∀ h : Fin (a + b), MixedInput ℂ
      (leftValence (wordAt v outer inner h)) (rightValence (wordAt v outer inner h)))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
    let Vin := innerInputs _ _ (fun h => leftValence (inner h))
      (fun h => rightValence (inner h)) U
    let Vext := externalInputs _ _ (fun h => leftValence (inner h))
      (fun h => rightValence (inner h)) U
    mixedComponent ℂ n m i j
        (orderedCoefficient outer n m P
          (insertFamily (fun h => leftValence (outer h))
            (fun h => rightValence (outer h)) v
            (leftValence (outer v)) (rightValence (outer v)) rfl rfl
            (orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v)) D Vin)
            Vext)) =
      ∑ s : (∀ h, Fin (leftValence (outer h) + 1) × Fin (rightValence (outer h) + 1)),
        ∑ t : (∀ h, Fin (leftValence (inner h) + 1) × Fin (rightValence (inner h) + 1)),
          wordCoefficient (P (i, j)) (componentWord outer s) *
            wordCoefficient (D (s v)) (componentWord inner t) *
              externalCoordinates outer v s Vext * coordinateProduct inner t Vin := by
  dsimp only
  exact specified_coefficient_component outer v inner n m P D _ _ i j

end ProjectiveTwistorEinsteinGerms.OriginalSpecifiedCoefficientComposition
end
