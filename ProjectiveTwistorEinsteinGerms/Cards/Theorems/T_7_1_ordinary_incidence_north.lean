module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields

/-!
# North-chart incidence pullback identities for an arbitrary independent ordinary object (§7.1)

For any independent unlabeled ordinary object `IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ`,
extracts the physical scale `(g, E, u, k)` on `ball 0 r` (`r > 0`, `g 0 = metric`, `E 0 = 1`,
`k 0 = κ` along `ℓ 0`) together with trace-freeness and continuity of the primed spin connection
and the three north-chart (`a = false`) incidence pullback identities:
1. `fderiv H p (alphaField g E false C p) = 0`;
2. `fderiv k p (alphaField g E false C p) = alphaLineAlpha (primedSpinConnDir ...) false ζ * k`;
3. `k² * τ(dH W) = alphaThetaForm g E false p W`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- North-chart incidence pullback identities, primed spin-connection trace-freeness, and
continuity for any independent unlabeled ordinary object. -/
def T_7_1_ordinary_incidence_north : Prop :=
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
      (∀ x ∈ ball (0 : Point) r, ∀ v : Point,
        SpinConnectionAlgebra.TraceFree (primedSpinConnDir g E x v)) ∧
      (∀ (m : Index) (p' q' : SpinIndex) (x₀ : Point), x₀ ∈ ball (0 : Point) r →
        ContinuousAt (fun x => primedSpinConn g E x m p' q') x₀) ∧
      (∀ (p : Point × ℂ) (i : ι),
        p.1 ∈ ball (0 : Point) r → AtlasInChart O (ℓ p.1 false p.2) i →
        (∀ C : SpinIndex,
          fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 false q.2) i) p
            (alphaField g E false C p) = 0) ∧
        (∀ C : SpinIndex,
          fderiv ℂ (fun q : Point × ℂ => k q.1 false q.2 i) p (alphaField g E false C p) =
            alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E false C p)) false p.2 *
              k p.1 false p.2 i) ∧
        (∀ W : Point × ℂ,
          k p.1 false p.2 i ^ 2 *
            τ i (atlasCoord φ (ℓ p.1 false p.2) i)
              (fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 false q.2) i) p W) =
            alphaThetaForm g E false p W))

end ProjectiveTwistorEinsteinGerms.Cards
