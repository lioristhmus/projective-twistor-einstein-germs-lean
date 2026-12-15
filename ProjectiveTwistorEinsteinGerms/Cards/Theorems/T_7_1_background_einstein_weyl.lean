module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

/-!
# Proposition 7.1 (parts a2 & b): Einstein equation and vanishing negative Weyl curvature / record

For any independent unlabeled ordinary object `IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ` (with
no label hypothesis, no contactness hypothesis on `τ`, and no membership in a generated image)
and any physical scale `g` (`IsOrdinaryPhysicalScale O φ ℓ lam aK τ g`), with numerical label
`Λ := markScalarCurvature g / 4` (including `Λ = 0`):
1. `g` is a marked holomorphic Einstein germ with constant `Λ`: `IsMarkedEinsteinGerm Λ g`;
2. `IsOrdinaryLabel O φ ℓ lam aK τ Λ`;
3. there exists an analytic `g`-orthonormal frame `E` on a positive ball `Metric.ball 0 r` with
   `E 0 = 1` on which the anti-self-dual Weyl spinor vanishes identically:
   `∀ x ∈ Metric.ball 0 r, ∀ A B C' D, negativeWeylSpinor Λ g E x A B C' D = 0`;
4. the negative free curvature record vanishes at every order: `∀ r : ℕ, germMinusRecord Λ g r = 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

/-- Einstein equation `IsMarkedEinsteinGerm Λ g` (for arbitrary `Λ : ℂ`, including `Λ = 0`),
vanishing negative Weyl spinor on a ball in an analytic `g`-orthonormal frame, and vanishing
negative free curvature record `germMinusRecord Λ g = 0` for any physical scale `g` of an
independent unlabeled ordinary object. -/
def T_7_1_background_einstein_weyl : Prop :=
  ∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ} {g : MetricField},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    IsOrdinaryPhysicalScale O φ ℓ lam aK τ g →
    let Λ : ℂ := markScalarCurvature g / 4
    IsMarkedEinsteinGerm Λ g ∧
    IsOrdinaryLabel O φ ℓ lam aK τ Λ ∧
    (∃ (r : ℝ) (E : Point → Matrix Index Index ℂ),
      0 < r ∧ E 0 = 1 ∧
      (∀ i j, AnalyticOnNhd ℂ (fun x => E x i j) (Metric.ball (0 : Point) r)) ∧
      (∀ x ∈ Metric.ball (0 : Point) r,
        (E x)ᵀ * g x * E x = metric ∧
        ∀ A B C' D : SpinIndex, negativeWeylSpinor Λ g E x A B C' D = 0)) ∧
    (∀ r : ℕ, germMinusRecord Λ g r = 0)

end ProjectiveTwistorEinsteinGerms.Cards
