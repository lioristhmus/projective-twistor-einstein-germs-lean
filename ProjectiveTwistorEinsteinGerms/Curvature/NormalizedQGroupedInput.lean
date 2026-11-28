module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQDegreeWeight
public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorHermitianNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQGroupedInput

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs NormalizedQDegreeWeight
open FullTensorHermitianNorm
open scoped BigOperators

/-- Exactly one scalar coordinate at order zero,and NONE at positive order. -/
abbrev ScalarIndex (j : ℕ) := Fin (if j = 0 then 1 else 0)

def scalarZero : ScalarIndex 0 := ⟨0,by decide⟩

/-- The original grouped record X0=(U0+,U0-,Lambda),Xj=(Uj+,Uj-)
for j>0. The zero-dimensional scalar factor adds no positive-order input. -/
abbrev GroupedInput (j : ℕ) :=
  (MixedInput ℂ (j + 4) j × MixedInput ℂ j (j + 4)) × (ScalarIndex j → ℂ)

abbrev GroupedIndex (j : ℕ) :=
  FullIndex (j + 4) j ⊕ (FullIndex j (j + 4) ⊕ ScalarIndex j)

/-- Original full tensor coordinates in the orthogonal direct sum.
All ordered spin slots and their original multiplicities are retained. -/
def groupedTensor (j : ℕ) : GroupedInput j →ₗ[ℂ] EuclideanSpace ℂ (GroupedIndex j) where
  toFun X := WithLp.toLp 2 (fun s => match s with
    | .inl k => fullTensor (j + 4) j X.1.1 k
    | .inr (.inl k) => fullTensor j (j + 4) X.1.2 k
    | .inr (.inr k) => X.2 k)
  map_add' X Y := by
    ext s
    rcases s with k | (k | k)
    · exact congrArg (fun T : EuclideanSpace ℂ (FullIndex (j + 4) j) => T k)
        ((fullTensor (j + 4) j).map_add X.1.1 Y.1.1)
    · exact congrArg (fun T : EuclideanSpace ℂ (FullIndex j (j + 4)) => T k)
        ((fullTensor j (j + 4)).map_add X.1.2 Y.1.2)
    · rfl
  map_smul' c X := by
    ext s
    rcases s with k | (k | k)
    · exact congrArg (fun T : EuclideanSpace ℂ (FullIndex (j + 4) j) => T k)
        ((fullTensor (j + 4) j).map_smul c X.1.1)
    · exact congrArg (fun T : EuclideanSpace ℂ (FullIndex j (j + 4)) => T k)
        ((fullTensor j (j + 4)).map_smul c X.1.2)
    · rfl

def groupedNorm (j : ℕ) (X : GroupedInput j) : ℝ := ‖groupedTensor j X‖

theorem groupedNorm_nonneg (j : ℕ) (X : GroupedInput j) : 0 ≤ groupedNorm j X :=
  norm_nonneg _

theorem groupedTensor_injective (j : ℕ) : Function.Injective (groupedTensor j) := by
  intro X Y h
  have hp : fullTensor (j + 4) j X.1.1 = fullTensor (j + 4) j Y.1.1 := by
    ext k
    exact congrArg (fun T : EuclideanSpace ℂ (GroupedIndex j) => T (.inl k)) h
  have hm : fullTensor j (j + 4) X.1.2 = fullTensor j (j + 4) Y.1.2 := by
    ext k
    exact congrArg (fun T : EuclideanSpace ℂ (GroupedIndex j) => T (.inr (.inl k))) h
  have hs : X.2 = Y.2 := funext (fun k =>
    congrArg (fun T : EuclideanSpace ℂ (GroupedIndex j) => T (.inr (.inr k))) h)
  exact Prod.ext (Prod.ext (fullTensor_injective (j + 4) j hp)
    (fullTensor_injective j (j + 4) hm)) hs

theorem groupedNorm_eq_zero_iff (j : ℕ) (X : GroupedInput j) :
    groupedNorm j X = 0 ↔ X = 0 := by
  rw [groupedNorm, norm_eq_zero, ← (groupedTensor j).map_zero]
  exact (groupedTensor_injective j).eq_iff

theorem groupedNorm_sq (j : ℕ) (X : GroupedInput j) :
    groupedNorm j X ^ 2 = fullNorm (j + 4) j X.1.1 ^ 2 +
      fullNorm j (j + 4) X.1.2 ^ 2 + ∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2 := by
  rw [groupedNorm, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ k, ‖fullTensor (j + 4) j X.1.1 k‖ ^ 2) +
    ((∑ k, ‖fullTensor j (j + 4) X.1.2 k‖ ^ 2) + ∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2) = _
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
  simp only [fullNorm, add_assoc]

theorem plus_norm_le (j : ℕ) (X : GroupedInput j) :
    fullNorm (j + 4) j X.1.1 ≤ groupedNorm j X := by
  have he := groupedNorm_sq j X
  have hs : 0 ≤ ∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [sq_nonneg (fullNorm j (j + 4) X.1.2),fullNorm_nonneg (j + 4) j X.1.1,
    groupedNorm_nonneg j X]

theorem minus_norm_le (j : ℕ) (X : GroupedInput j) :
    fullNorm j (j + 4) X.1.2 ≤ groupedNorm j X := by
  have he := groupedNorm_sq j X
  have hs : 0 ≤ ∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [sq_nonneg (fullNorm (j + 4) j X.1.1),fullNorm_nonneg j (j + 4) X.1.2,
    groupedNorm_nonneg j X]

def plusProjection (j : ℕ) : GroupedInput j →ₗ[ℂ] MixedInput ℂ (j + 4) j :=
  (LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _)

def minusProjection (j : ℕ) : GroupedInput j →ₗ[ℂ] MixedInput ℂ j (j + 4) :=
  (LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _)

def scalarProjection (j : ℕ) : GroupedInput j →ₗ[ℂ] ℂ :=
  if h : j = 0 then
    (LinearMap.proj (⟨0,by simp [h]⟩ : ScalarIndex j)).comp (LinearMap.snd ℂ _ _)
  else 0

theorem scalar_norm_le (j : ℕ) (X : GroupedInput j) :
    ‖scalarProjection j X‖ ≤ groupedNorm j X := by
  by_cases h : j = 0
  · subst j
    have he := groupedNorm_sq 0 X
    have hs : (∑ k : ScalarIndex 0, ‖X.2 k‖ ^ 2) = ‖X.2 scalarZero‖ ^ 2 := by
      simp [ScalarIndex,scalarZero]
    rw [hs] at he
    change ‖X.2 scalarZero‖ ≤ groupedNorm 0 X
    nlinarith [sq_nonneg (fullNorm 4 0 X.1.1),sq_nonneg (fullNorm 0 4 X.1.2),
      norm_nonneg (X.2 scalarZero),groupedNorm_nonneg 0 X]
  · simp only [scalarProjection,dite_eq_right h,LinearMap.zero_apply,norm_zero]
    exact groupedNorm_nonneg j X

def scalarTensor : ℂ →ₗ[ℂ] MixedInput ℂ 0 0 :=
  (mixedRecordLinearEquiv ℂ 0 0).symm.toLinearMap.comp (LinearMap.pi (fun _ => LinearMap.id))

theorem scalarTensor_norm (c : ℂ) : fullNorm 0 0 (scalarTensor c) = ‖c‖ := by
  apply (sq_eq_sq₀ (fullNorm_nonneg _ _ _) (norm_nonneg _)).mp
  rw [fullNorm_sq_eq]
  simp [scalarTensor,mixedComponent_inverse]

/-- The three original choices:positive,negative,scalar. A scalar choice
at positive order has ZERO projection,not an extra independent variable. -/
def typedVariable (j : ℕ) (c : Fin 3) : RecordVariable :=
  Fin.cases (.inr ⟨j,(0,(0,0))⟩)
    (fun c => Fin.cases (.inr ⟨j,(1,(0,0))⟩) (fun _ => .inl ()) c) c

def typedProjection (j : ℕ) (c : Fin 3) :
    GroupedInput j →ₗ[ℂ] MixedInput ℂ (leftValence (typedVariable j c))
      (rightValence (typedVariable j c)) := by
  refine Fin.cases ?_ (fun c' => ?_) c
  · exact plusProjection j
  · refine Fin.cases ?_ (fun _ => ?_) c'
    · exact minusProjection j
    · exact scalarTensor.comp (scalarProjection j)

theorem typedProjection_norm_le (j : ℕ) (c : Fin 3) (X : GroupedInput j) :
    fullNorm (leftValence (typedVariable j c)) (rightValence (typedVariable j c))
      (typedProjection j c X) ≤ groupedNorm j X := by
  fin_cases c
  · exact plus_norm_le j X
  · exact minus_norm_le j X
  · change fullNorm 0 0 (scalarTensor (scalarProjection j X)) ≤ _
    rw [scalarTensor_norm]
    exact scalar_norm_le j X

theorem typedProjection_inactive (j : ℕ) (h : j ≠ 0) (X : GroupedInput j) :
    typedProjection j 2 X = 0 := by
  change scalarTensor (scalarProjection j X) = 0
  simp only [scalarProjection,dite_eq_right h,LinearMap.zero_apply,map_zero]

theorem typedVariable_order (j : ℕ) (c : Fin 3) (h : c ≠ 2 ∨ j = 0) :
    recordOrder (typedVariable j c) = j := by
  fin_cases c
  · rfl
  · rfl
  · have hj : j = 0 := h.resolve_left (by simp)
    subst j
    rfl

def originalGrouped (U : FreeLists ℂ) (Λ : ℂ) (j : ℕ) : GroupedInput j :=
  (U j,fun _ => Λ)

/-- The original native input on every AVAILABLE typed choice;all complex
free lists and the independent scalar are retained. -/
theorem typedProjection_original (U : FreeLists ℂ) (Λ : ℂ) (j : ℕ) (c : Fin 3)
    (h : c ≠ 2 ∨ j = 0) :
    typedProjection j c (originalGrouped U Λ j) = originalInput U Λ (typedVariable j c) := by
  fin_cases c
  · rfl
  · rfl
  · have hj : j = 0 := h.resolve_left (by simp)
    subst j
    rfl

/-- The original two-chirality output with scalar derivative zero. -/
def pairInput (j : ℕ) (P : MixedInput ℂ (j + 4) j) (M : MixedInput ℂ j (j + 4)) :
    GroupedInput j := ((P,M),0)

theorem pair_norm_le (j : ℕ) (P : MixedInput ℂ (j + 4) j)
    (M : MixedInput ℂ j (j + 4)) :
    groupedNorm j (pairInput j P M) ≤ fullNorm (j + 4) j P + fullNorm j (j + 4) M := by
  have he := groupedNorm_sq j (pairInput j P M)
  simp only [pairInput,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero,add_zero] at he
  apply (sq_le_sq₀ (groupedNorm_nonneg j (pairInput j P M))
    (add_nonneg (fullNorm_nonneg (j + 4) j P) (fullNorm_nonneg j (j + 4) M))).mp
  change groupedNorm j ((P,M),0) ^ 2 ≤ _
  rw [he]
  nlinarith [mul_nonneg (fullNorm_nonneg (j + 4) j P) (fullNorm_nonneg j (j + 4) M)]

end ProjectiveTwistorEinsteinGerms.NormalizedQGroupedInput
end
