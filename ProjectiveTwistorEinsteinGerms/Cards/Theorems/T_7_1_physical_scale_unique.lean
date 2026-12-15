module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Proposition 7.1 (part a1): uniqueness of the physical scale `g_+` and numerical label `Λ`

For any unlabeled ordinary object (`IsOrdinaryUnlabeled`, with no label hypothesis and no
contactness hypothesis on `τ`), any two physical scales `g₁, g₂` (`IsOrdinaryPhysicalScale`)
agree as metric germs at the mark (`g₁ =ᶠ[𝓝 0] g₂`), satisfy `g₁ 0 = FixedTangent.metric`, are
symmetric and nondegenerate near `0`, and yield the same `markScalarCurvature`; hence the
numerical label `Λ` (`IsOrdinaryLabel`) is unique.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields Filter
open scoped Topology

/-- Uniqueness of the physical scale germ `g_+` (together with `g 0 = η`, symmetry,
nondegeneracy, and `markScalarCurvature` invariance) and of the numerical label `Λ`. -/
def T_7_1_physical_scale_unique : Prop :=
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ} {g₁ g₂ : MetricField},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    IsOrdinaryPhysicalScale O φ ℓ lam aK τ g₁ →
    IsOrdinaryPhysicalScale O φ ℓ lam aK τ g₂ →
    g₁ =ᶠ[𝓝 (0 : MPt)] g₂ ∧
    g₁ 0 = FixedTangent.metric ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ i j, g₁ x i j = g₁ x j i) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), (g₁ x).det ≠ 0) ∧
    markScalarCurvature g₁ = markScalarCurvature g₂) ∧
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ} {Λ₁ Λ₂ : ℂ},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    IsOrdinaryLabel O φ ℓ lam aK τ Λ₁ →
    IsOrdinaryLabel O φ ℓ lam aK τ Λ₂ →
    Λ₁ = Λ₂)

end ProjectiveTwistorEinsteinGerms.Cards
