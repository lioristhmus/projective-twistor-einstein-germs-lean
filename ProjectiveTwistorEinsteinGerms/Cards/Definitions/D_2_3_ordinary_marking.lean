module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_data

/-!
# Definition 2.3: the marking of `ℓ` and the root calibration `α|_ℓ = d_o ∘ κ^{-4}`
# (manuscript 196–205)

The marked coordinates of `M` are `v^{AA'}` (`MPt = (S ⊗ S')`-indexed, first index
unprimed). The marking identifies `ℓ = ℓ_0` with `ℙ(S'_o)` by the chart coordinate
`ζ = π_{1'}/π_{0'}` (north frame `π_{0'}`, south frame `π_{1'}`, `ξ = 1/ζ`), so the section
`π_{A'}` of `𝒪(1)` has north coefficients `(1, ζ)` and south coefficients `(ξ, 1)`.

Marking of the normal bundle: there are sections `u_A` (`A = 0, 1`) of
`TZ_+|_ℓ ⊗ 𝒪(-1)`, independent of `ℓ̇` at every point, such that the Kodaira map is
`v ↦ v^{AA'} π_{A'} u_A` modulo `Tℓ` (the incidence `ω^A = x^{AA'} π_{A'}`, line 142).
This is `N_{ℓ/Z_+} ≅ S_o ⊗ 𝒪(1)` compatibly with `T_o M ≅ S ⊗ S'`.

Adjunction identification `d_o : 𝒪(-4) ≅ K_{Z_+}|_ℓ`: the section of `K ⊗ 𝒪(4)` along `ℓ`
taking the value `1` on `(V, u_0, u_1)`, where `V` is the `𝒪(-2)`-valued tangent field
dual to `π_{A'} dπ^{A'}` (`V = -∂_ζ` north, `V = ∂_ξ` south, line 98), and `u_0 ∧ u_1`
is `ε_{01} = 1`. As sections, `α|_ℓ = d_o ∘ κ^{-4}` is `aK · κ^4 = d_o`, that is
`aK · κ^4 · det(V, u_0, u_1) = 1` in every chart. The determinant does not depend on
the choice of the `u_A` modulo `Tℓ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The coefficient of the section `π_{A'}` of `𝒪(1)` on `ℙ(S')` in the chart `a` at `ζ`. -/
def p1LinearCoeff (a : Bool) (ζ : ℂ) (A' : FixedTangent.SpinIndex) : ℂ :=
  if a then (if A' = 0 then ζ else 1) else (if A' = 0 then 1 else ζ)

/-- The marking of `N_{ℓ/Z_+} ≅ S_o ⊗ 𝒪(1)` by sections `u_A` of `TZ_+|_ℓ ⊗ 𝒪(-1)`. -/
def IsOrdinaryMarking {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (u : FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)) : Prop :=
  (∀ A, IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ 0) (-1) (u A)) ∧
  (∀ a ζ j, AtlasInChart O (ℓ 0 a ζ) j →
    LinearIndependent ℂ ![curveVel φ (ℓ 0) a ζ j, u 0 a ζ j, u 1 a ζ j]) ∧
  (∀ (v : MPt) a ζ j, AtlasInChart O (ℓ 0 a ζ) j → ∃ t : ℂ,
    deriv (fun s : ℂ => atlasCoord φ (ℓ (s • v) a ζ) j) 0 -
      ∑ A, (∑ A', v (A, A') * p1LinearCoeff a ζ A') • u A a ζ j =
        t • curveVel φ (ℓ 0) a ζ j)

/-- The root calibration `α|_ℓ = d_o ∘ κ^{-4}` with the marking `u`. -/
def IsOrdinaryRootCalibration {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (aK : ι → (Fin 3 → ℂ) → ℂ) (κ : Bool → ℂ → ι → ℂ)
    (u : FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)) : Prop :=
  ∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i →
    aK i (atlasCoord φ (ℓ 0 a ζ) i) * κ a ζ i ^ 4 *
      (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (ℓ 0) a ζ i,
        u 0 a ζ i, u 1 a ζ i]).det = 1

/-- The data and conditions of Definition 2.3 except the numerical label `Λ`:
`IsOrdinaryDataPartial` together with a marking for which the root calibration holds. -/
def IsOrdinaryUnlabeled {ι : Type} (U : ι → Set (Fin 3 → ℂ))
    (O : ι → ι → Set (Fin 3 → ℂ)) (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)) (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (aK : ι → (Fin 3 → ℂ) → ℂ) (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β : ι → ι → (Fin 3 → ℂ) → ℂ) (κ : Bool → ℂ → ι → ℂ) : Prop :=
  IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ ∧
  ∃ u, IsOrdinaryMarking O φ ℓ u ∧ IsOrdinaryRootCalibration O φ ℓ aK κ u

end ProjectiveTwistorEinsteinGerms.Cards
