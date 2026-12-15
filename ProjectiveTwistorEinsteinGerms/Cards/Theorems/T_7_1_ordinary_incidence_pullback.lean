module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms

/-!
# Incidence pullback identities for an arbitrary independent ordinary object (Boundary B1 / §7.1)

For any independent unlabeled ordinary object `IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ`
(arbitrary index type `ι`, arbitrary `Λ : ℂ` including `Λ = 0`, no contactness assumption on `τ`),
produces the physical scale `(g, E, u, k)` on `ball 0 r` (`r > 0`, `g 0 = metric`, `E 0 = 1`,
`k 0 = κ` along `ℓ 0`) and proves in BOTH `ℙ¹` charts `a : Bool`, at every `p = (x, ζ) ∈ ball 0 r × ℂ`
and every atlas chart `i : ι` containing `ℓ x a ζ`, the four exact incidence pullback identities:
1. Alpha-field kernel: `fderiv ℂ (fun q => atlasCoord φ (ℓ q.1 a q.2) i) p (alphaField g E a C p) = 0`;
2. Calibration transport along alpha fields:
   `fderiv ℂ (fun q => k q.1 a q.2 i) p (alphaField g E a C p) =
      alphaLineAlpha (primedSpinConnDir g E x (alphaSpaceVec E a C p)) a ζ * k x a ζ i`;
3. Exact pullback of `τ`:
   `k x a ζ i ^ 2 * τ i (atlasCoord φ (ℓ x a ζ) i)
      (fderiv ℂ (fun q => atlasCoord φ (ℓ q.1 a q.2) i) p W) = alphaThetaForm g E a p W`;
4. Exact pullback of `aK` to `alphaThreeForm`:
   `aK i (atlasCoord φ (ℓ x a ζ) i) * k x a ζ i ^ 4 *
      det₃(dH W₀, dH W₁, dH W₂) = alphaThreeForm g E a p W₀ W₁ W₂`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Incidence pullback identities (alpha kernel, calibration transport, exact `τ` pullback
to `alphaThetaForm`, and exact `aK` pullback to `alphaThreeForm`) in both `ℙ¹` charts
for any independent unlabeled ordinary object. -/
def T_7_1_ordinary_incidence_pullback : Prop :=
  ∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    ∃ (r : ℝ) (g : MetricField) (E : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ)
      (u : MPt → FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ))
      (k : MPt → Bool → ℂ → ι → ℂ),
      0 < r ∧
      (∀ a, IsAtlasHolOn O φ (ball (0 : MPt) r ×ˢ Set.univ)
        (fun p : MPt × ℂ => ℓ p.1 a p.2)) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun x => g x i j) (ball (0 : MPt) r)) ∧
      (∀ x ∈ ball (0 : MPt) r, ∀ i j, g x i j = g x j i) ∧
      g 0 = FixedTangent.metric ∧
      (∀ i j, AnalyticOnNhd ℂ (fun x => E x i j) (ball (0 : MPt) r)) ∧
      E 0 = 1 ∧
      (∀ x ∈ ball (0 : MPt) r, IsUnit (E x).det ∧
        (E x).transpose * g x * E x = FixedTangent.metric) ∧
      (∀ x ∈ ball (0 : MPt) r,
        IsLineEmbedding O φ (ℓ x) ∧
        IsOrdinaryMarking O φ (fun y => ℓ (x + (E x).mulVec y)) (u x) ∧
        IsLineCentralCalibration O φ lam τ (ℓ x) (k x) ∧
        IsOrdinaryRootCalibration O φ (fun y => ℓ (x + (E x).mulVec y)) aK (k x) (u x)) ∧
      (∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → k 0 a ζ i = κ a ζ i) ∧
      (∀ a i, DifferentiableOn ℂ (fun p : MPt × ℂ => k p.1 a p.2 i)
        {p : MPt × ℂ | p.1 ∈ ball (0 : MPt) r ∧ AtlasInChart O (ℓ p.1 a p.2) i}) ∧
      (∀ A a i, DifferentiableOn ℂ (fun p : MPt × ℂ => u p.1 A a p.2 i)
        {p : MPt × ℂ | p.1 ∈ ball (0 : MPt) r ∧ AtlasInChart O (ℓ p.1 a p.2) i}) ∧
      (∀ (a : Bool) (p : Point × ℂ) (i : ι),
        p.1 ∈ ball (0 : Point) r → AtlasInChart O (ℓ p.1 a p.2) i →
        (∀ C : SpinIndex,
          fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p
            (alphaField g E a C p) = 0) ∧
        (∀ C : SpinIndex,
          fderiv ℂ (fun q : Point × ℂ => k q.1 a q.2 i) p (alphaField g E a C p) =
            alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E a C p)) a p.2 *
              k p.1 a p.2 i) ∧
        (∀ W : Point × ℂ,
          k p.1 a p.2 i ^ 2 *
            τ i (atlasCoord φ (ℓ p.1 a p.2) i)
              (fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W) =
            alphaThetaForm g E a p W) ∧
        (∀ W₀ W₁ W₂ : Point × ℂ,
          aK i (atlasCoord φ (ℓ p.1 a p.2) i) * k p.1 a p.2 i ^ 4 *
            (Matrix.of ![fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W₀,
              fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W₁,
              fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W₂]).det =
            alphaThreeForm g E a p W₀ W₁ W₂))

end ProjectiveTwistorEinsteinGerms.Cards
