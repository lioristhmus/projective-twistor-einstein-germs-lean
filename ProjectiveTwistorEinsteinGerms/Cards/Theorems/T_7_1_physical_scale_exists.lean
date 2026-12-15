module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Block OBX: existence of the physical scale `g_+` from `IsOrdinaryUnlabeled`

Proves that every unlabeled ordinary object (`IsOrdinaryUnlabeled`, without any label hypothesis
`IsOrdinaryLabel` or contactness hypothesis on `τ`) admits an analytic physical scale metric
`g : MetricField` satisfying `IsOrdinaryPhysicalScale O φ ℓ lam aK τ g`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields

/-- Every unlabeled ordinary object admits a physical scale `g` (`IsOrdinaryPhysicalScale`). -/
def T_7_1_physical_scale_exists : Prop :=
  ∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    ∃ g : MetricField, IsOrdinaryPhysicalScale O φ ℓ lam aK τ g

end ProjectiveTwistorEinsteinGerms.Cards
