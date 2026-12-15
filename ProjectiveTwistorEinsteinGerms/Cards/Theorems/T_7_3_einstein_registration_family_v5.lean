module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology
open Filter
open FixedTangent PlaneWaves CoordinateFields Metric

/-- Apply the Penrose inverse to a joint massless field on the very same
family of normal self-dual backgrounds, producing ordinary representatives,
both exact free records and comparison in both directions. The same root is normalized to one on both closed angular unit discs throughout a neighbourhood of the retained set. -/
def T_7_3_einstein_registration_family_v5 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ),
    IsOpen W → IsCompact K → K.Nonempty → K ⊆ W →
    (∀ p ∈ W, IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧ IsRadialFrameOn (g p) ρ (E p) ∧
      ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor (Λ p) (g p) (E p) x A B C D = 0) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ p ∈ W, IsNegMasslessOn (g p) (E p) ρ (ψ p)) →
    (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ)) →
    ∃ Z : P → OrdinaryTuple Bool, HasEinsteinRegistrationFamilyV1 W K Λ g ρ E ψ Z ∧
      (∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ a : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 → (Z q).κ a z a = 1)

end ProjectiveTwistorEinsteinGerms.Cards
