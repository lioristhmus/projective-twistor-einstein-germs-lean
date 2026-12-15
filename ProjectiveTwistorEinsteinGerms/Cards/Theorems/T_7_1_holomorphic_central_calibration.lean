module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Block OBX-2: jointly holomorphic central calibration `k(x)` of `L|_{ℓ_x} ≅ 𝒪(1)`

Given any unlabeled ordinary object (`IsOrdinaryUnlabeled`), constructs on an open ball
`B = Metric.ball 0 r` around `0` a jointly holomorphic family `k : MPt → Bool → ℂ → ι → ℂ`
satisfying `IsLineCentralCalibration O φ lam τ (ℓ x) (k x)` for every `x ∈ B` and
`k 0 = κ` along `ℓ 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- OBX-2: existence of a jointly holomorphic central calibration `k(x)` extending `κ`. -/
def T_7_1_holomorphic_central_calibration : Prop :=
  ∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    ∃ (r : ℝ) (k : MPt → Bool → ℂ → ι → ℂ),
      0 < r ∧
      (∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r ×ˢ Set.univ)
        (fun p : MPt × ℂ => ℓ p.1 a p.2)) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r,
        IsLineEmbedding O φ (ℓ x) ∧
        IsLineCentralCalibration O φ lam τ (ℓ x) (k x)) ∧
      (∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → k 0 a ζ i = κ a ζ i) ∧
      (∀ a i, DifferentiableOn ℂ (fun p : MPt × ℂ => k p.1 a p.2 i)
        {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r ∧ AtlasInChart O (ℓ p.1 a p.2) i})

end ProjectiveTwistorEinsteinGerms.Cards
