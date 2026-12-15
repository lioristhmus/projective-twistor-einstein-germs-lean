module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_marking
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

/-!
# Definition 2.3: the numerical label `Λ = -3 H(I_τ, I_τ)` of an ordinary object
# (manuscript 213, 1394–1402, 970–980)

The label is read in the physical scale `g_+` (manuscript line 1402: "In the physical
scale `σ = 1`, the same actual form is `π_{A'} Dπ^{A'}`").

`IsOrdinaryPhysicalScale`: `g` is an analytic metric germ on `M` such that, at every `x` near
the mark, the ordinary object is calibrated at `ℓ_x` exactly as Definition 2.3 calibrates it
at `ℓ_0`, in an orthonormal spin frame of `g` at `x`. Concretely there are
* a linear frame `E : T_o M → T_x M` (`E v` has spin components `v^{AA'}`), with
  `g_x(E v, E v') = η(v, v')`;
* a reparametrized family `m` of the lines near `ℓ_x` (`m y` parametrizes `ℓ_{x + E y}`), so
  that `m 0` is `ℓ_x` identified with `ℙ(S'_x)`;
* a marking `u` of `N_{ℓ_x} ≅ S_x ⊗ 𝒪(1)` (`IsOrdinaryMarking` for `m`), a calibration `k`
  of `L|_{ℓ_x} ≅ 𝒪(1)`, the root calibration `α|_{ℓ_x} = d_x ∘ k^{-4}` and the central
  calibration `k²(τ|_{Tℓ_x}) = π_{A'} dπ^{A'}`.
At `x = 0` the witnesses are `E = id`, `m = ℓ`, `k = κ` and the marking of the object, so
`g 0 = η`.

In the scale `σ ≡ 1` the prolongation (line 978) is `μ = 0`, `ρ = -J/4` with
`J = Scal/6`, so `-3 H(I_τ, I_τ) = -3 (2σρ + |μ|²) = Scal(g_+)/4`. `IsOrdinaryLabel` takes
this value at the mark. That it is constant, that `Ric(g_+) = Λ g_+` (Proposition 7.1), and
that the germ of `g` (hence `Λ`) is unique are theorems, not part of the definition.
The sign convention of `d_x` is that of `IsOrdinaryRootCalibration` (H11).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- `k` is a calibration `L|_σ ≅ 𝒪(1)` along the line `σ` (a nowhere vanishing section of
`L^{-1} ⊗ 𝒪(1)`) for which `k² (τ|_{Tσ}) = π_{A'} dπ^{A'}` (`-dζ` north, `dξ` south). -/
def IsLineCentralCalibration {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)) (σ : Bool → ℂ → ι × (Fin 3 → ℂ))
    (k : Bool → ℂ → ι → ℂ) : Prop :=
  (∀ a i, DifferentiableOn ℂ (fun ζ => k a ζ i) {ζ | AtlasInChart O (σ a ζ) i}) ∧
  (∀ a ζ i j, AtlasInChart O (σ a ζ) i → AtlasInChart O (σ a ζ) j →
    k a ζ j = (lam i j (atlasCoord φ (σ a ζ) i))⁻¹ * k a ζ i) ∧
  (∀ (ζ : ℂ) i, ζ ≠ 0 → AtlasInChart O (σ false ζ) i → AtlasInChart O (σ true ζ⁻¹) i →
    k false ζ i = ζ * k true ζ⁻¹ i) ∧
  (∀ a ζ i, AtlasInChart O (σ a ζ) i → k a ζ i ≠ 0) ∧
  (∀ a ζ i, AtlasInChart O (σ a ζ) i →
    k a ζ i ^ 2 * τ i (atlasCoord φ (σ a ζ) i) (curveVel φ σ a ζ i) =
      if a then 1 else -1)

/-- `g` is the physical scale `g_+` (`σ ≡ 1`) of the ordinary data: near the mark, the
object is calibrated at every line `ℓ_x` in an orthonormal spin frame of `g` at `x`. -/
def IsOrdinaryPhysicalScale {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ) (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)) (g : MetricField) : Prop :=
  (∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
  ∀ᶠ x in 𝓝 (0 : MPt), ∃ (E : MPt →L[ℂ] MPt) (m : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
      (k : Bool → ℂ → ι → ℂ) (u : FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)),
    (∀ v v' : MPt, ∑ c, ∑ d, E v c * g x c d * E v' d =
      ∑ c, ∑ d, v c * FixedTangent.metric c d * v' d) ∧
    (∃ W ∈ 𝓝 (0 : MPt), ∀ a,
      IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × ℂ => m y.1 a y.2)) ∧
    (∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ, ∃ a' ζ',
      AtlasSame O φ (m y a ζ) (ℓ (x + E y) a' ζ')) ∧
    IsLineEmbedding O φ (m 0) ∧
    IsOrdinaryMarking O φ m u ∧
    IsLineCentralCalibration O φ lam τ (m 0) k ∧
    IsOrdinaryRootCalibration O φ m aK k u

/-- The scalar curvature of `g` at the mark, with the actual inverse and Ricci trace used in
`IsMarkedEinsteinGerm`. -/
def markScalarCurvature (g : MetricField) : ℂ :=
  ∑ b, ∑ c, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g 0 b c *
    WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
      0 b c

/-- `Λ` is the numerical label `-3 H(I_τ, I_τ)` of the ordinary data: `Λ = Scal(g_+)(o)/4`
for a physical scale `g_+`. -/
def IsOrdinaryLabel {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ) (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)) (Λ : ℂ) : Prop :=
  ∃ g : MetricField, IsOrdinaryPhysicalScale O φ ℓ lam aK τ g ∧
    Λ = markScalarCurvature g / 4

/-- An ordinary object of `𝔚_Λ` (Definition 2.3, without the moving comparison and the
physical arrow admission of §8). -/
def IsOrdinaryObject {ι : Type} (Λ : ℂ) (U : ι → Set (Fin 3 → ℂ))
    (O : ι → ι → Set (Fin 3 → ℂ)) (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)) (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (aK : ι → (Fin 3 → ℂ) → ℂ) (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β : ι → ι → (Fin 3 → ℂ) → ℂ) (κ : Bool → ℂ → ι → ℂ) : Prop :=
  IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ ∧ IsOrdinaryLabel O φ ℓ lam aK τ Λ

end ProjectiveTwistorEinsteinGerms.Cards
