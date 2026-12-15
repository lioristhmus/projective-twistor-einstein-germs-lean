module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Definition 2.3 (partial): the data of an ordinary object (manuscript 194–213)

This file holds the data and the conditions that do not need the marking.
The marking and the root calibration `α|_ℓ = d_o ∘ κ^{-4}` are in `D_2_3_ordinary_marking`
(`IsOrdinaryUnlabeled`), the numerical label `Λ = -3 H(I_τ, I_τ)` is in `D_2_3_ordinary_label`,
and the fixed-mark comparisons are in `D_2_3_ordinary_comparison`. The moving comparison
(`j_B`) and the physical arrow admission (§8) are not drafted.

Data on a threefold atlas `Z_+` (transitions `φ`):
* the line family `ℓ : M → (ℙ¹ → Z_+)` over the marked germ of `M`, `ℓ = ℓ_0`;
* a line bundle `L` with scalar transitions `lam` (coefficients `s_j = lam * s_i`);
* the root `α : L^{-4} ≅ K_{Z_+}`, a nowhere vanishing section `aK` of `K ⊗ L^4`:
  `aK_j(φ y) · det Dφ(y) = lam(y)^4 · aK_i(y)`;
* `τ ∈ H⁰(Ω¹ ⊗ L²)`: `τ_j(φ y) ∘ Dφ(y) = lam(y)^2 · τ_i(y)`;
* `β`, a Čech one-cocycle of `L^{-6}` on the atlas cover (chart-`i` coefficients):
  `β_il = β_ij + lam_ij^6 · β_jl ∘ φ_ij`;
* `κ : L|_ℓ ≅ 𝒪(1)`, a nowhere vanishing section `k` of `L^{-1} ⊗ 𝒪(1)` along `ℓ`.
Conditions: the line family is holomorphic, each `ℓ_x` is an embedded `ℙ¹`,
`N_{ℓ/Z_+} ≅ 𝒪(1)²` (two sections of `TZ_+|_ℓ ⊗ 𝒪(-1)` spanning the normal spaces),
completeness (the Kodaira map `v ↦ ∂_v ℓ_x mod Tℓ_x` is bijective onto the sections of
the normal bundle, read on lifts to `TZ_+|_{ℓ_x}`, using `H¹(ℙ¹, 𝒪(2)) = 0`), and the
central calibration `κ²(τ|_{Tℓ}) = π_{A'} dπ^{A'}`, which is `-dζ` in the north chart and
`dξ` in the south chart (manuscript line 98).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The Jacobian matrix of a transition. -/
def transJac {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (y : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ f y).toLinearMap

/-- The derivative of the curve `σ` in chart `j`, in the coordinate of the `ℙ¹` chart `a`. -/
def curveVel {ι : Type} {n : ℕ} (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (σ : Bool → ℂ → ι × (Fin n → ℂ)) (a : Bool) (ζ : ℂ) (j : ι) : Fin n → ℂ :=
  deriv (fun ζ' => atlasCoord φ (σ a ζ') j) ζ

/-- A section along a map `σ` of `ℙ¹` (two standard charts) of a rank-`r` bundle, twisted
by `𝒪(k)`. -/
def IsCurveVecSection {ι : Type} {n r : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (σ : Bool → ℂ → ι × (Fin n → ℂ)) (k : ℤ) (s : Bool → ℂ → ι → (Fin r → ℂ)) : Prop :=
  (∀ a i, DifferentiableOn ℂ (fun ζ => s a ζ i) {ζ | AtlasInChart O (σ a ζ) i}) ∧
  (∀ a ζ i j, AtlasInChart O (σ a ζ) i → AtlasInChart O (σ a ζ) j →
    s a ζ j = (G i j (atlasCoord φ (σ a ζ) i)).mulVec (s a ζ i)) ∧
  (∀ (ζ : ℂ) i, ζ ≠ 0 → AtlasInChart O (σ false ζ) i → AtlasInChart O (σ true ζ⁻¹) i →
    s false ζ i = ζ ^ k • s true ζ⁻¹ i)

/-- The line `σ` (a map of `ℙ¹`) is well defined and embedded. -/
def IsLineEmbedding {ι : Type} {n : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (σ : Bool → ℂ → ι × (Fin n → ℂ)) : Prop :=
  (∀ a ζ a' ζ', P1Same a ζ a' ζ' → AtlasSame O φ (σ a ζ) (σ a' ζ')) ∧
  (∀ a ζ a' ζ', AtlasSame O φ (σ a ζ) (σ a' ζ') → P1Same a ζ a' ζ') ∧
  (∀ a ζ j, AtlasInChart O (σ a ζ) j → curveVel φ σ a ζ j ≠ 0)

/-- The data and the stated conditions of an ordinary object (partial Definition 2.3).
This predicate is only a component of `IsOrdinaryUnlabeled` (which adds the marking) and must
not be used on its own: without the marking, the parametrization of the central line is not
tied to `ℙ(S'_o)`, and the calibration of the contact form along the line (manuscript line 211)
weakens to `τ|_{Tℓ₀} ≠ 0`. -/
def IsOrdinaryDataPartial {ι : Type} (U : ι → Set (Fin 3 → ℂ))
    (O : ι → ι → Set (Fin 3 → ℂ)) (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)) (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (aK : ι → (Fin 3 → ℂ) → ℂ) (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β : ι → ι → (Fin 3 → ℂ) → ℂ) (κ : Bool → ℂ → ι → ℂ) : Prop :=
  IsHoloAtlas 3 U O φ ∧ IsHoloLineBundle U O φ lam ∧
  (∃ W ∈ 𝓝 (0 : MPt), ∀ a,
    IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × ℂ => ℓ y.1 a y.2)) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), IsLineEmbedding O φ (ℓ x) ∧
    (∀ v : MPt, (∀ a ζ j, AtlasInChart O (ℓ x a ζ) j → ∃ t : ℂ,
        deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) j) 0 = t • curveVel φ (ℓ x) a ζ j) →
      v = 0) ∧
    (∀ u, IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) 0 u → ∃ v : MPt,
      ∀ a ζ j, AtlasInChart O (ℓ x a ζ) j → ∃ t : ℂ,
        u a ζ j - deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) j) 0 =
          t • curveVel φ (ℓ x) a ζ j)) ∧
  (∃ u₁ u₂ : Bool → ℂ → ι → (Fin 3 → ℂ),
    IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ 0) (-1) u₁ ∧
    IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ 0) (-1) u₂ ∧
    ∀ a ζ j, AtlasInChart O (ℓ 0 a ζ) j →
      LinearIndependent ℂ ![curveVel φ (ℓ 0) a ζ j, u₁ a ζ j, u₂ a ζ j]) ∧
  (∀ i, DifferentiableOn ℂ (aK i) (U i) ∧ ∀ y ∈ U i, aK i y ≠ 0) ∧
  (∀ i j, ∀ y ∈ O i j, aK j (φ i j y) * (transJac (φ i j) y).det = lam i j y ^ 4 * aK i y) ∧
  (∀ i, DifferentiableOn ℂ (τ i) (U i)) ∧
  (∀ i j, ∀ y ∈ O i j, ∀ w, τ j (φ i j y) (fderiv ℂ (φ i j) y w) = lam i j y ^ 2 * τ i y w) ∧
  (∀ i j, DifferentiableOn ℂ (β i j) (O i j)) ∧
  (∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
    β i l y = β i j y + lam i j y ^ 6 * β j l (φ i j y)) ∧
  (∀ a i, DifferentiableOn ℂ (fun ζ => κ a ζ i) {ζ | AtlasInChart O (ℓ 0 a ζ) i}) ∧
  (∀ a ζ i j, AtlasInChart O (ℓ 0 a ζ) i → AtlasInChart O (ℓ 0 a ζ) j →
    κ a ζ j = (lam i j (atlasCoord φ (ℓ 0 a ζ) i))⁻¹ * κ a ζ i) ∧
  (∀ (ζ : ℂ) i, ζ ≠ 0 → AtlasInChart O (ℓ 0 false ζ) i → AtlasInChart O (ℓ 0 true ζ⁻¹) i →
    κ false ζ i = ζ * κ true ζ⁻¹ i) ∧
  (∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → κ a ζ i ≠ 0) ∧
  (∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i →
    κ a ζ i ^ 2 * τ i (atlasCoord φ (ℓ 0 a ζ) i) (curveVel φ (ℓ 0) a ζ i) =
      if a then 1 else -1)

end ProjectiveTwistorEinsteinGerms.Cards
