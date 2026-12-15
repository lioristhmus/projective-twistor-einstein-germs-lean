module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Proposition 7.3. Linearize on one common disk for a family of marked
Einstein deformations whose negative records vary as t times the input.
The label is constant in t, but can vary with the other parameters.
The output has joint spatial and parameter regularity on the original ball. -/
def T_7_3_linearized_weyl_family_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W : Set P) (Λ : P → ℂ) (R_t ρ : ℝ)
    (g : P × ℂ → MetricField) (E : P × ℂ → Point → Matrix Index Index ℂ)
    (U : P → (r : ℕ) → Spinor.FreeMinus ℂ r),
    IsOpen W → 0 < R_t → 0 < ρ →
    (∀ i j, AnalyticOnNhd ℂ (fun q : (P × ℂ) × Point => g q.1 q.2 i j)
      ((W ×ˢ ball (0 : ℂ) R_t) ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : (P × ℂ) × Point => E q.1 q.2 i j)
      ((W ×ˢ ball (0 : ℂ) R_t) ×ˢ ball (0 : Point) ρ)) →
    (∀ p ∈ W, ∀ t ∈ ball (0 : ℂ) R_t,
      IsMarkedNormalEinsteinOn (Λ p) (g (p,t)) ρ ∧ IsRadialFrameOn (g (p,t)) ρ (E (p,t)) ∧
      germMinusRecord (Λ p) (g (p,t)) = fun r => t • U p r) →
    let ψ := fun p => linearizedNegWeyl (Λ p) (fun t => g (p,t)) (fun t => E (p,t))
    (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ)) ∧
    ∀ p ∈ W,
      (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor (Λ p) (g (p,0)) (E (p,0)) x A B C D = 0) ∧
      IsNegMasslessOn (g (p,0)) (E (p,0)) ρ (ψ p) ∧ negMasslessFreeRecord (ψ p) = U p

end ProjectiveTwistorEinsteinGerms.Cards
