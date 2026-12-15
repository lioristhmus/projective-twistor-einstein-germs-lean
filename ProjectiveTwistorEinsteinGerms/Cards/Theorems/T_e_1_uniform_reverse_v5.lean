module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- E.1, E.4 and E.5. A single pair of smaller charts works over a
neighbourhood of the retained compact. Each ordinary input on the common
overlap has a bounded splitting of the actual inverse defect. The operator
estimate applies separately at each parameter, without regularity in that
parameter. For holomorphic families the splitting is jointly holomorphic
and bounded on the product. Mixed jets of both the input and the moving
evaluation point determine the jets of the same splitting and defect. -/
def T_e_1_uniform_reverse_v5 : Prop :=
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
    let kp := fun (p : P) (b : (Fin 3 → ℂ) → ℂ) =>
      e1PenroseInverse (g p) (E p) (φ p) (Γ p) (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) b)
    let ret := fun p b z => kp p b z - b z
    let v := fun p b => e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (ret p b)
    let cob := fun p b z => e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
      v p b true (φ p false true z) - v p b false z
    let admissible := fun (b : P → (Fin 3 → ℂ) → ℂ) =>
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ O_in)
    ∀ K : Set P, IsCompact K → K ⊆ I →
      ∃ (W : Set P) (R : Set (Fin 3 → ℂ)) (d C : ℝ),
        IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ I ∧
        IsOpen R ∧ R ⊆ O_in ∧ 0 < d ∧ d < ε ∧ 0 < C ∧
        let Q := e1QuotientBox d (21/20)
        (∀ a, closure Q ⊆ U_in a) ∧
        (∀ p ∈ W, ∀ z ∈ O p false true, z ∈ Q → φ p false true z ∈ Q → z ∈ R) ∧
        (∀ p ∈ W, ∀ b, AnalyticOnNhd ℂ b O_in →
          AnalyticOnNhd ℂ (kp p b) R ∧
          (∀ a, AnalyticOnNhd ℂ (v p b a) Q) ∧
          (∀ z ∈ O p false true, z ∈ Q → φ p false true z ∈ Q → ret p b z = cob p b z) ∧
          (∃ B : ℝ, 0 < B ∧ ∀ a, ∀ z ∈ Q, ‖v p b a z‖ ≤ B) ∧
          ∀ M : ℝ, 0 ≤ M → (∀ z ∈ O_in, ‖b z‖ ≤ M) →
            ∀ a, ∀ z ∈ Q, ‖v p b a z‖ ≤ C * M) ∧
        (∀ b, admissible b →
          AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => kp w.1 (b w.1) w.2) (W ×ˢ R) ∧
          (∀ a, AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => v w.1 (b w.1) a w.2)
            (closure W ×ˢ closure Q)) ∧
          (∀ p ∈ W, ∀ z ∈ O p false true, z ∈ Q → φ p false true z ∈ Q →
            ret p (b p) z = cob p (b p) z) ∧
          ∃ B : ℝ, 0 < B ∧ ∀ p ∈ closure W, ∀ a, ∀ z ∈ closure Q, ‖v p (b p) a z‖ ≤ B) ∧
        ∀ p ∈ W, ∀ (N : ℕ) b c, admissible b → admissible c →
          (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
          ∀ z z' : P → (Fin 3 → ℂ), h5JetEq N p z z' → z p ∈ Q →
            (∀ a, h5JetEq N p (fun u => v u (b u) a (z u)) (fun u => v u (c u) a (z' u))) ∧
            (z p ∈ O p false true → φ p false true (z p) ∈ Q →
              h5JetEq N p (fun u => kp u (b u) (z u)) (fun u => kp u (c u) (z' u)) ∧
              h5JetEq N p (fun u => ret u (b u) (z u)) (fun u => ret u (c u) (z' u)) ∧
              h5JetEq N p (fun u => ret u (b u) (z u)) (fun u => cob u (c u) (z' u)))

end ProjectiveTwistorEinsteinGerms.Cards
end
