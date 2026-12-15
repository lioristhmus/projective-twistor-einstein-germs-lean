module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Restriction along arbitrary analytic parameter curves through any point.
The contour, its inverse and the kernel cochain use the already chosen maps,
varying along the curve. The two inputs at each parameter share the background. -/
def T_e_5_analytic_curve_restriction_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (I : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
    (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
    (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsHoloShortLeafFamily I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
    ∀ (W : Set ℂ) (γ : ℂ → P), IsOpen W → (0 : ℂ) ∈ W →
      AnalyticOnNhd ℂ γ W → Set.MapsTo γ W I →
    IsHoloShortLeafFamily W (Λ ∘ γ) (g ∘ γ) ρ (E ∘ γ) R₀ r ε
      (U ∘ γ) (O ∘ γ) U_in O_in (φ ∘ γ) (H ∘ γ) (Γ ∘ γ) ∧
    ∀ N : ℕ,
    (∀ (b₁ b₂ h : ℂ → (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => b₁ q.1 q.2) (W ×ˢ O_in) →
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => b₂ q.1 q.2) (W ×ˢ O_in) →
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => h q.1 q.2) (W ×ˢ O_in) →
      (∀ t ∈ W, ∀ z ∈ O_in, b₁ t z - b₂ t z = t ^ (N + 1) * h t z) →
      (∀ x ∈ ball (0 : Point) ε, ∀ B,
        JetCongruent N
          (fun t => e1CurvedContour2Chart (g (γ t)) (E (γ t)) (H (γ t)) (Γ (γ t)) (b₁ t) x B)
          (fun t => e1CurvedContour2Chart (g (γ t)) (E (γ t)) (H (γ t)) (Γ (γ t)) (b₂ t) x B)) ∧
      ∃ δ' : ℝ, 0 < δ' ∧ δ' < ε ∧
        ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
          JetCongruent N
            (fun t => e1CoboundaryCochain (g (γ t)) (E (γ t)) (H (γ t)) (Γ (γ t)) (b₁ t) a z)
            (fun t => e1CoboundaryCochain (g (γ t)) (E (γ t)) (H (γ t)) (Γ (γ t)) (b₂ t) a z)) ∧
    (∀ (ρ' : ℝ) (ψ₁ ψ₂ χ : ℂ → Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ →
      (∀ t ∈ W, IsNegMasslessOn (g (γ t)) (E (γ t)) ρ' (ψ₁ t) ∧
        IsNegMasslessOn (g (γ t)) (E (γ t)) ρ' (ψ₂ t) ∧ IsNegMasslessOn (g (γ t)) (E (γ t)) ρ' (χ t)) →
      (∀ B, AnalyticOnNhd ℂ (fun q : ℂ × Point => ψ₁ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ') ∧
        AnalyticOnNhd ℂ (fun q : ℂ × Point => ψ₂ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ') ∧
        AnalyticOnNhd ℂ (fun q : ℂ × Point => χ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ')) →
      (∀ t ∈ W, ∀ x ∈ ball (0 : Point) ρ', ∀ B, ψ₁ t x B - ψ₂ t x B = t ^ (N + 1) * χ t x B) →
      ∀ z ∈ O_in,
        JetCongruent N
          (fun t => e1PenroseInverse (g (γ t)) (E (γ t)) (φ (γ t)) (Γ (γ t)) (ψ₁ t) z)
          (fun t => e1PenroseInverse (g (γ t)) (E (γ t)) (φ (γ t)) (Γ (γ t)) (ψ₂ t) z))

end ProjectiveTwistorEinsteinGerms.Cards
