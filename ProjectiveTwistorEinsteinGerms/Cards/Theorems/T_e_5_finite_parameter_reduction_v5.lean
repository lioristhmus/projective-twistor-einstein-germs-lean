module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Descent to the full parameter Taylor neighbourhood of every order of
two supplied holomorphic inputs on the very same background, including all
mixed derivatives. A single box works for the kernel cochain at every point
of a given compact set, for all directions, orders and both charts. -/
def T_e_5_finite_parameter_reduction_v5 : Prop :=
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
    (∀ (p : P), p ∈ I → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
      (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
      ∀ x ∈ ball (0 : Point) ε, ∀ B,
        h5JetEq N p
          (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B)
          (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B)) ∧
    (∀ (p : P), p ∈ I → ∀ (N : ℕ) (ρ' : ℝ) (ψ ξ : P → Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ →
      (∀ u ∈ I, IsNegMasslessOn (g u) (E u) ρ' (ψ u) ∧ IsNegMasslessOn (g u) (E u) ρ' (ξ u)) →
      (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ') ∧
        AnalyticOnNhd ℂ (fun q : P × Point => ξ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ')) →
      (∀ x ∈ ball (0 : Point) ρ', ∀ B, h5JetEq N p (fun u => ψ u x B) (fun u => ξ u x B)) →
      ∀ z ∈ O_in,
        h5JetEq N p
          (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ψ u) z)
          (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ξ u) z)) ∧
    ∀ K : Set P, IsCompact K → K ⊆ I →
      ∃ (W : Set P) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < δ ∧ δ < ε ∧
        (∀ a, e1QuotientBox δ (11/10) ⊆ U_in a) ∧
        ∀ (p : P), p ∈ W → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
          (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
            e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B = 0) →
          (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
            e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B = 0) →
          (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
          ∀ a : Bool, ∀ z ∈ e1QuotientBox δ (11/10),
            h5JetEq N p
              (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (b u) a z)
              (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (c u) a z)

end ProjectiveTwistorEinsteinGerms.Cards
end
