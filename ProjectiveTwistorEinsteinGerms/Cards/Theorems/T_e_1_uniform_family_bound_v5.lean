module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Theorem E.1, lines 3564–3581 and 3680–3694. On any compact in the common
inner overlap, one neighbourhood of the retained parameter compact, one source
radius and one operator bound work simultaneously for all the backgrounds and
all their analytic negative massless fields. The two input bounds measure
components and either their coordinate derivatives or their frame covariant
derivatives in the fixed radial frames. The field need not vary holomorphically
in the background. The same representative
is holomorphic and has the prescribed contour on the common source ball. -/
def T_e_1_uniform_family_bound_v5 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
    (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
    (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
    ∀ K : Set P, IsCompact K → K ⊆ W →
    ∀ Z : Set (Fin 3 → ℂ), IsCompact Z → Z ⊆ O_in →
    ∃ (W₀ : Set P) (r₁ C : ℝ), IsOpen W₀ ∧ K ⊆ W₀ ∧ W₀ ⊆ W ∧
      0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
      ∀ p ∈ W₀, ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g p) (E p) ρ' ψ →
        let b := e1PenroseInverse (g p) (E p) (φ p) (Γ p) ψ
        AnalyticOnNhd ℂ b (O p false true) ∧
        (∀ x ∈ ball (0 : Point) ε, ∀ B, e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) b x B = ψ x B) ∧
        ∀ M₀ M₁ : ℝ, 0 ≤ M₀ → 0 ≤ M₁ →
          (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
            ‖ψ x B‖ ≤ M₀ ∧ (‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁ ∨
              ∀ A A', ‖e1FrameCovDeriv (g p) (E p) ψ x A A' B‖ ≤ M₁)) →
          ∀ z ∈ Z, ‖b z‖ ≤ C * (M₀ + M₁)

end ProjectiveTwistorEinsteinGerms.Cards
