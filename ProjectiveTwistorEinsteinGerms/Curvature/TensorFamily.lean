module

public import ProjectiveTwistorEinsteinGerms.Curvature.CovariantActionComponents

/-!
# Entire ordered tensor families and their component families

The equivalence preserves every order, finite prefix equality and the actual
top-order tensor difference. No compatibility or existence property is part
of the data. List/tuple transport uses the actual inverse equivalence.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent HighestCurvature OrderZeroCurvature OrderedCurvature

abbrev Family := (r : ℕ) → Form r

def familyOfRaw (F : RawFamily) : Family := familyTensor F

def rawOfFamily (Φ : Family) : RawFamily := fun w =>
  (fun s : Σ n, Fin n → Index => components (Φ s.1) s.2) (List.equivSigmaTuple w)

theorem rawOfFamily_ofFn (Φ : Family) {r : ℕ} (v : Fin r → Index) :
    rawOfFamily Φ (List.ofFn v) = components (Φ r) v := by
  change (fun s : Σ n, Fin n → Index => components (Φ s.1) s.2)
    (List.equivSigmaTuple (List.equivSigmaTuple.symm ⟨r, v⟩)) = _
  rw [Equiv.apply_symm_apply]

theorem rawOfFamily_familyOfRaw (F : RawFamily) : rawOfFamily (familyOfRaw F) = F := by
  funext w
  change components (familyTensor F w.length) w.get = F w
  rw [components_familyTensor]
  change F (List.ofFn w.get) = F w
  rw [List.ofFn_get]

theorem familyOfRaw_rawOfFamily (Φ : Family) : familyOfRaw (rawOfFamily Φ) = Φ := by
  funext r
  apply components_injective r
  change components (familyTensor (rawOfFamily Φ) r) = components (Φ r)
  rw [components_familyTensor]
  funext v
  exact rawOfFamily_ofFn Φ v

def familyRawLinearEquiv : Family ≃ₗ[ℂ] RawFamily where
  toFun := rawOfFamily
  invFun := familyOfRaw
  left_inv := familyOfRaw_rawOfFamily
  right_inv := rawOfFamily_familyOfRaw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem family_equality_iff (P : ℕ → Prop) (Φ Ψ : Family) :
    (∀ w, P w.length → rawOfFamily Φ w = rawOfFamily Ψ w) ↔
      ∀ r, P r → Φ r = Ψ r := by
  constructor
  · intro h r hr
    apply components_injective r
    funext v
    have he := h (List.ofFn v) (by simpa only [List.length_ofFn] using hr)
    rwa [rawOfFamily_ofFn, rawOfFamily_ofFn] at he
  · intro h w hw
    change components (Φ w.length) w.get = components (Ψ w.length) w.get
    rw [h w.length hw]

theorem sameThrough_family_iff (N : ℕ) (Φ Ψ : Family) :
    SameThrough N (rawOfFamily Φ) (rawOfFamily Ψ) ↔ ∀ r, r ≤ N → Φ r = Ψ r :=
  family_equality_iff (fun r => r ≤ N) Φ Ψ

theorem sameBelow_family_iff (N : ℕ) (Φ Ψ : Family) :
    SameBelow N (rawOfFamily Φ) (rawOfFamily Ψ) ↔ ∀ r, r < N → Φ r = Ψ r :=
  family_equality_iff (fun r => r < N) Φ Ψ

theorem tensor_topDifference_family (r : ℕ) (Φ Ψ : Family) :
    tensor (topDifference r (rawOfFamily Φ) (rawOfFamily Ψ)) = Φ r - Ψ r := by
  apply components_injective r
  rw [components_tensor]
  funext v a b c d
  change rawOfFamily Φ (List.ofFn v) a b c d - rawOfFamily Ψ (List.ofFn v) a b c d = _
  rw [rawOfFamily_ofFn, rawOfFamily_ofFn]
  rfl

end ProjectiveTwistorEinsteinGerms.TensorCurvature
