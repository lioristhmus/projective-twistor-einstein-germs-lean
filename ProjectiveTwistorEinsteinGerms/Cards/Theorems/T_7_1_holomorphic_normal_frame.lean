module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Block OBX-1: holomorphic normal marking and preliminary frame from `IsOrdinaryUnlabeled`

Given any unlabeled ordinary object (`IsOrdinaryUnlabeled`), constructs on an open ball
`B = Metric.ball 0 r` around `0`:
* an analytic frame `E₀ : MPt → Matrix Index Index ℂ` with `E₀ 0 = 1`;
* jointly holomorphic sections `uN : MPt → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)` such that
  at every `x ∈ B`, `ℓ x` is an embedded line, `IsOrdinaryMarking` holds for
  `y ↦ ℓ (x + (E₀ x).mulVec y)` and `uN x`, and at `x = 0` the root calibration
  `IsOrdinaryRootCalibration O φ ℓ aK κ (uN 0)` holds.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- OBX-1: existence of a holomorphic preliminary frame `E₀` and normal marking `uN` on a ball. -/
def T_7_1_holomorphic_normal_frame : Prop :=
  ∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    ∃ (r : ℝ) (E₀ : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ)
      (uN : MPt → FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)),
      0 < r ∧
      (∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r ×ˢ Set.univ)
        (fun p : MPt × ℂ => ℓ p.1 a p.2)) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun x => E₀ x i j) (Metric.ball (0 : MPt) r)) ∧
      E₀ 0 = 1 ∧
      (∀ x ∈ Metric.ball (0 : MPt) r,
        IsLineEmbedding O φ (ℓ x) ∧
        IsOrdinaryMarking O φ (fun y => ℓ (x + (E₀ x).mulVec y)) (uN x)) ∧
      IsOrdinaryRootCalibration O φ ℓ aK κ (uN 0) ∧
      (∀ A a i, DifferentiableOn ℂ (fun p : MPt × ℂ => uN p.1 A a p.2 i)
        {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r ∧ AtlasInChart O (ℓ p.1 a p.2) i})

end ProjectiveTwistorEinsteinGerms.Cards
