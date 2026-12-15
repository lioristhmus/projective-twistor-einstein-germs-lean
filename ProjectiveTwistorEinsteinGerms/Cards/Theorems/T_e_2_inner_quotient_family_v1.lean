module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient

/-!
# Appendix E.2 to E.5. Common inner domains of a moving short-leaf atlas

Restrict each quotient chart to transverse sections with Euclidean spacetime
norm less than r/2, and restrict each transition at both ends. Compactness
gives one incidence radius and fixed inner domains on an open neighborhood
of the retained compactum. All the hit, transition and graph maps are unchanged.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Uniform restriction from the moving holomorphic charts to the two-chart
family used by the Penrose operators. Joint graph regularity near the closed
angular core is required even at angles of norm exactly 4/3. -/
def T_e_2_inner_quotient_family_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ) (R r : ℝ)
    (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
    (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsOpen W → IsCompact K → K.Nonempty → K ⊆ W → R ≤ ρ →
    (∀ b ∈ W, IsMarkedNormalEinsteinOn (Λ b) (g b) ρ ∧ IsRadialFrameOn (g b) ρ (E b) ∧
      HasFlatCommutingAlpha (g b) (E b) R ∧
      IsShortLeafQuotient (g b) (E b) R r (U b) (O b) (φ b) (Ψ b) (H b) (Γ b)
        (e1QuotientSkyLine (H b))) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ a, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ W ∧ q.2 ∈ U q.1 a}) →
    IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ W ∧ q.2 ∈ O q.1 false true} →
    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 false true q.2)
      {q | q.1 ∈ W ∧ q.2 ∈ O q.1 false true} →
    (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
      (W ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2))) →
    (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
      {q | q.1 ∈ W ∧ q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧ q.2.2 ∈ U q.1 a}) →
    (∀ b ∈ W, ∀ a, ∀ ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ),
      Γ b a 0 ![0, 0, ζ] = (0, ζ) ∧ ContinuousAt
        (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
        (b, 0, ![0, 0, ζ])) →
    let U' : P → Bool → Set (Fin 3 → ℂ) := fun b a =>
      {z ∈ U b a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
    let O' : P → Bool → Bool → Set (Fin 3 → ℂ) := fun b a c =>
      {z ∈ O b a c | z ∈ U' b a ∧ φ b a c z ∈ U' b c}
    ∃ (V : Set P) (ε : ℝ) (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ)),
      K ⊆ V ∧ V ⊆ W ∧ 0 < ε ∧ ε < r / 2 ∧
      IsHoloShortLeafFamily V Λ g ρ E R (r / 2) ε U' O' U_in O_in φ H Γ

end ProjectiveTwistorEinsteinGerms.Cards
