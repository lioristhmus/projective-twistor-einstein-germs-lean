module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKCoefficients

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedKMixedInputs

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OrderedCurvatureFactors NormalizedKCoefficients OriginalRecordHorizontalBracket
open OriginalHorizontalQRecursion

abbrev TargetInput (r : ℕ) := FreePlus ℂ r × FreeMinus ℂ r
abbrev CurvatureInput := TargetInput 0 × ℂ

/-- The literal original mixed component, without rescaling or pure-tensor restriction. -/
def rowLinear (r : ℕ) (q : ProjectionRow r) : TargetInput r →ₗ[ℂ] ℂ :=
  if q.1 = 0 then
    (mixedComponent ℂ (r + 4) r q.2.1 q.2.2).comp (LinearMap.fst ℂ _ _)
  else (mixedComponent ℂ r (r + 4) q.2.2 q.2.1).comp (LinearMap.snd ℂ _ _)

theorem rowLinear_record (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (q : ProjectionRow r) :
    rowLinear r q (U r) = recordAssignment U Λ (.inr ⟨r, q⟩) := by
  by_cases h : q.1 = 0 <;> simp [rowLinear, recordAssignment, h]

def curvatureValue (V : CurvatureInput) : RecordVariable → ℂ
  | .inl _ => V.2
  | .inr ⟨0, q⟩ => rowLinear 0 q V.1
  | .inr ⟨_ + 1, _⟩ => 0

/-- Only order-zero curvature and the independent cosmological scalar are used. -/
def curvatureCoordinates : CurvatureInput →ₗ[ℂ] (RecordVariable → ℂ) where
  toFun := curvatureValue
  map_add' V W := by
    funext z
    rcases z with u | ⟨j, q⟩
    · rfl
    · cases j <;> simp [curvatureValue, map_add]
  map_smul' c V := by
    funext z
    rcases z with u | ⟨j, q⟩
    · rfl
    · cases j <;> simp [curvatureValue, map_smul]

def targetValue (r : ℕ) (V : TargetInput r) : RecordVariable → ℂ
  | .inl _ => 0
  | .inr ⟨j, q⟩ => if h : j = r then rowLinear r (h ▸ q) V else 0

def targetCoordinates (r : ℕ) : TargetInput r →ₗ[ℂ] (RecordVariable → ℂ) where
  toFun := targetValue r
  map_add' V W := by
    funext z
    rcases z with u | ⟨j, q⟩
    · simp [targetValue]
    · by_cases h : j = r <;> simp [targetValue, h, map_add]
  map_smul' c V := by
    funext z
    rcases z with u | ⟨j, q⟩
    · simp [targetValue]
    · by_cases h : j = r <;> simp [targetValue, h, map_smul]

def mixedCoefficientMap (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    CurvatureInput →ₗ[ℂ] TargetInput r →ₗ[ℂ] ℂ where
  toFun V := (KcoefficientMap a b r q (curvatureCoordinates V)).comp (targetCoordinates r)
  map_add' V W := by
    apply LinearMap.ext
    intro T
    change KcoefficientMap a b r q (curvatureCoordinates (V + W)) (targetCoordinates r T) =
      KcoefficientMap a b r q (curvatureCoordinates V) (targetCoordinates r T) +
        KcoefficientMap a b r q (curvatureCoordinates W) (targetCoordinates r T)
    simp only [map_add, LinearMap.add_apply]
  map_smul' c V := by
    apply LinearMap.ext
    intro T
    change KcoefficientMap a b r q (curvatureCoordinates (c • V)) (targetCoordinates r T) =
      c • KcoefficientMap a b r q (curvatureCoordinates V) (targetCoordinates r T)
    simp only [map_smul, LinearMap.smul_apply]

theorem curvatureCoordinates_record (U : FreeLists ℂ) (Λ : ℂ) (z : RecordVariable)
    (hz : CurvatureFactor z) :
    curvatureCoordinates (U 0, Λ) z = recordAssignment U Λ z := by
  rcases z with u | ⟨j, q⟩
  · cases u
    rfl
  · change j = 0 at hz
    subst j
    exact rowLinear_record U Λ 0 q

theorem targetCoordinates_record (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (q : ProjectionRow r) :
    targetCoordinates r (U r) (.inr ⟨r, q⟩) = recordAssignment U Λ (.inr ⟨r, q⟩) := by
  change targetValue r (U r) (.inr ⟨r, q⟩) = _
  simp only [targetValue, dite_true]
  exact rowLinear_record U Λ r q

/-- A finite bilinear map on the original two mixed tensor pairs and independent Lambda.
Its two input positions remain independent even when r=0. -/
theorem mixedCoefficientMap_original (U : FreeLists ℂ) (Λ : ℂ) (a b : Index)
    (r : ℕ) (q : ProjectionRow r) :
    mixedCoefficientMap a b r q (U 0, Λ) (U r) = KRows U Λ r a (b, q) := by
  change KcoefficientMap a b r q (curvatureCoordinates (U 0, Λ))
    (targetCoordinates r (U r)) = _
  rw [← KcoefficientMap_diagonal U Λ a b r q]
  apply KcoefficientMap_curvature_target_congr
  · exact curvatureCoordinates_record U Λ
  · intro k
    exact targetCoordinates_record U Λ r (q.1, k)

end ProjectiveTwistorEinsteinGerms.NormalizedKMixedInputs
end
