module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Block OBX (core): holomorphic calibrated spin frame and physical scale from `IsOrdinaryUnlabeled`

Given any unlabeled ordinary object (`IsOrdinaryUnlabeled`, with no label assumption and no
contactness assumption on `τ`), constructs on an open ball `B = Metric.ball 0 r` around the mark:
* an analytic symmetric metric field `g` with `g 0 = FixedTangent.metric`;
* an analytic invertible frame `E : MPt → Matrix Index Index ℂ` with `E 0 = 1` and
  `(E x).transpose * g x * E x = FixedTangent.metric`;
* jointly holomorphic normal markings `u x` of `N_{ℓ_x} ≅ S_x ⊗ 𝒪(1)` and central calibrations
  `k x` of `L|_{ℓ_x} ≅ 𝒪(1)` (`k 0 = κ` along `ℓ_0`) satisfying `IsOrdinaryMarking`,
  `IsLineCentralCalibration`, and `IsOrdinaryRootCalibration` at every `x ∈ B`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Existence of a holomorphic calibrated physical-scale frame `(g, E, u, k)` on a ball around `0`
from `IsOrdinaryUnlabeled` alone. -/
def T_7_1_holomorphic_scale_frame : Prop :=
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
      (∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r ×ˢ Set.univ)
        (fun p : MPt × ℂ => ℓ p.1 a p.2)) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun x => g x i j) (Metric.ball (0 : MPt) r)) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r, ∀ i j, g x i j = g x j i) ∧
      g 0 = FixedTangent.metric ∧
      (∀ i j, AnalyticOnNhd ℂ (fun x => E x i j) (Metric.ball (0 : MPt) r)) ∧
      E 0 = 1 ∧
      (∀ x ∈ Metric.ball (0 : MPt) r, IsUnit (E x).det ∧
        (E x).transpose * g x * E x = FixedTangent.metric) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r,
        IsLineEmbedding O φ (ℓ x) ∧
        IsOrdinaryMarking O φ (fun y => ℓ (x + (E x).mulVec y)) (u x) ∧
        IsLineCentralCalibration O φ lam τ (ℓ x) (k x) ∧
        IsOrdinaryRootCalibration O φ (fun y => ℓ (x + (E x).mulVec y)) aK (k x) (u x)) ∧
      (∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → k 0 a ζ i = κ a ζ i) ∧
      (∀ a i, DifferentiableOn ℂ (fun p : MPt × ℂ => k p.1 a p.2 i)
        {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r ∧ AtlasInChart O (ℓ p.1 a p.2) i}) ∧
      (∀ A a i, DifferentiableOn ℂ (fun p : MPt × ℂ => u p.1 A a p.2 i)
        {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r ∧ AtlasInChart O (ℓ p.1 a p.2) i})

end ProjectiveTwistorEinsteinGerms.Cards
