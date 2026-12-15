module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison

/-!
# Definition 2.3: equivalence relation properties of `OrdinaryClassEquiv` and `OrdinaryComparable`

Proves reflexivity, symmetry, and transitivity of both:
1. `OrdinaryClassEquiv` for holomorphic `L^{-6}`-cocycles along `ℓ_0` on a holomorphic atlas;
2. `OrdinaryComparable` for ordinary objects satisfying `IsOrdinaryDataPartial`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Equivalence relation properties (reflexivity, symmetry, transitivity) of `OrdinaryClassEquiv`
and `OrdinaryComparable`. -/
def T_2_3_ordinary_comparable_equiv : Prop :=
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
      {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
      {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {β : ι → ι → (Fin 3 → ℂ) → ℂ},
      IsHoloAtlas 3 U O φ → (∀ a ζ, (ℓ 0 a ζ).2 ∈ U (ℓ 0 a ζ).1) →
      OrdinaryClassEquiv U O φ ℓ lam β β) ∧
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
      {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
      {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {β β' : ι → ι → (Fin 3 → ℂ) → ℂ},
      OrdinaryClassEquiv U O φ ℓ lam β β' → OrdinaryClassEquiv U O φ ℓ lam β' β) ∧
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
      {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
      {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {β₁ β₂ β₃ : ι → ι → (Fin 3 → ℂ) → ℂ},
      IsHoloAtlas 3 U O φ → IsHoloLineBundle U O φ lam →
      (∀ i j, DifferentiableOn ℂ (β₁ i j) (O i j)) →
      (∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
        β₁ i l y = β₁ i j y + lam i j y ^ 6 * β₁ j l (φ i j y)) →
      (∀ i j, DifferentiableOn ℂ (β₂ i j) (O i j)) →
      (∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
        β₂ i l y = β₂ i j y + lam i j y ^ 6 * β₂ j l (φ i j y)) →
      (∀ i j, DifferentiableOn ℂ (β₃ i j) (O i j)) →
      (∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
        β₃ i l y = β₃ i j y + lam i j y ^ 6 * β₃ j l (φ i j y)) →
      OrdinaryClassEquiv U O φ ℓ lam β₁ β₂ → OrdinaryClassEquiv U O φ ℓ lam β₂ β₃ →
      OrdinaryClassEquiv U O φ ℓ lam β₁ β₃) ∧
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
      {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
      {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
      {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
      {κ : Bool → ℂ → ι → ℂ},
      IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ →
      OrdinaryComparable U O φ ℓ lam aK τ β κ U O φ ℓ lam aK τ β κ) ∧
  (∀ {ι κ' : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
      {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
      {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
      {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
      {κ : Bool → ℂ → ι → ℂ}
      {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
      {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
      {lam' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
      {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
      {κc' : Bool → ℂ → κ' → ℂ},
      IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ →
      IsOrdinaryDataPartial U' O' φ' ℓ' lam' aK' τ' β' κc' →
      OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam' aK' τ' β' κc' →
      OrdinaryComparable U' O' φ' ℓ' lam' aK' τ' β' κc' U O φ ℓ lam aK τ β κ) ∧
  (∀ {ι₁ ι₂ ι₃ : Type}
      {U₁ : ι₁ → Set (Fin 3 → ℂ)} {O₁ : ι₁ → ι₁ → Set (Fin 3 → ℂ)}
      {φ₁ : ι₁ → ι₁ → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι₁ × (Fin 3 → ℂ)}
      {lam₁ : ι₁ → ι₁ → (Fin 3 → ℂ) → ℂ} {aK₁ : ι₁ → (Fin 3 → ℂ) → ℂ}
      {τ₁ : ι₁ → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι₁ → ι₁ → (Fin 3 → ℂ) → ℂ}
      {κ₁ : Bool → ℂ → ι₁ → ℂ}
      {U₂ : ι₂ → Set (Fin 3 → ℂ)} {O₂ : ι₂ → ι₂ → Set (Fin 3 → ℂ)}
      {φ₂ : ι₂ → ι₂ → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → ι₂ × (Fin 3 → ℂ)}
      {lam₂ : ι₂ → ι₂ → (Fin 3 → ℂ) → ℂ} {aK₂ : ι₂ → (Fin 3 → ℂ) → ℂ}
      {τ₂ : ι₂ → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : ι₂ → ι₂ → (Fin 3 → ℂ) → ℂ}
      {κ₂ : Bool → ℂ → ι₂ → ℂ}
      {U₃ : ι₃ → Set (Fin 3 → ℂ)} {O₃ : ι₃ → ι₃ → Set (Fin 3 → ℂ)}
      {φ₃ : ι₃ → ι₃ → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₃ : MPt → Bool → ℂ → ι₃ × (Fin 3 → ℂ)}
      {lam₃ : ι₃ → ι₃ → (Fin 3 → ℂ) → ℂ} {aK₃ : ι₃ → (Fin 3 → ℂ) → ℂ}
      {τ₃ : ι₃ → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₃ : ι₃ → ι₃ → (Fin 3 → ℂ) → ℂ}
      {κ₃ : Bool → ℂ → ι₃ → ℂ},
      IsOrdinaryDataPartial U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ →
      IsOrdinaryDataPartial U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ →
      IsOrdinaryDataPartial U₃ O₃ φ₃ ℓ₃ lam₃ aK₃ τ₃ β₃ κ₃ →
      OrdinaryComparable U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ →
      OrdinaryComparable U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ U₃ O₃ φ₃ ℓ₃ lam₃ aK₃ τ₃ β₃ κ₃ →
      OrdinaryComparable U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₃ O₃ φ₃ ℓ₃ lam₃ aK₃ τ₃ β₃ κ₃)

end ProjectiveTwistorEinsteinGerms.Cards
