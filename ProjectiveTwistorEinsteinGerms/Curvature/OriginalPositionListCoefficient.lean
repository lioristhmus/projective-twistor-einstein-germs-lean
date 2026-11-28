module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPositionListCoefficientCore
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHQPositionList

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPositionListCoefficient

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OrderedSpencerRecursion
open scoped BigOperators

/-- Every literal term of this fixed typed piece occurs in the ACTUAL
original derive LIST at the SAME original position and coefficient product.
Zero terms are included; no aggregate noncancellation premise is used. -/
theorem positionPart_mem_native {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (D : RecordVariable → Expansion RecordVariable)
    (P : Expansion RecordVariable) (t : ℂ × List RecordVariable)
    (ht : t ∈ positionPart outer inner v D P) : t ∈ derive D P := by
  classical
  obtain ⟨o, ho, hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hi
  have hv := selected_position_in_bounds outer v P o ho
  have hd' : d ∈ D (o.2.get ⟨v.val, hv⟩) := by
    have hm := (List.mem_filter.mp hd).1
    simpa only [selected_position_get outer v P o ho] using hm
  rw [OriginalHQPositionList.derive_positions]
  apply List.mem_flatMap.mpr
  refine ⟨o, (List.mem_filter.mp ho).1, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨v.val, hv⟩, by simp, ?_⟩
  exact List.mem_map.mpr ⟨d, hd', rfl⟩

/-- Direct specialization to the ORIGINAL finite-stage HQ source LIST.
The actual generator contains the original leading term plus recursive Q;
the original output row, chirality and independent scalar are unchanged. -/
theorem original_HQ_position_coefficient {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (h k : Index) (r : ℕ) (q : ProjectionRow r)
    (w : List RecordVariable) :
    wordCoefficient (positionPart outer inner v (generator (stage r) k)
        (recursiveWord h r q)) w =
      ∑ s : (∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1)),
        ∑ t : (∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1)),
          (wordCoefficient (recursiveWord h r q) (componentWord outer s) *
            wordCoefficient (generator (stage r) k (componentVariable (outer v) (s v)))
              (componentWord inner t)) *
                (if (componentWord outer s).take v.val ++ componentWord inner t ++
                  (componentWord outer s).drop (v.val + 1) = w then 1 else 0) := by
  exact wordCoefficient_positionPart outer inner v (generator (stage r) k)
    (recursiveWord h r q) w

end ProjectiveTwistorEinsteinGerms.OriginalPositionListCoefficient
end
