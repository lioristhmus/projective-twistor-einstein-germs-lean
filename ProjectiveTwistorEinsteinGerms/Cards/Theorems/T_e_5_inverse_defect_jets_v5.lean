module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

/-- E.5, Taylor reduction of the actual inverse defect. Use the canonical
splitting of K(P(b)) - b on the same varying short-leaf atlas. Neither
input is required to be in the kernel. One output domain works for all
orders, mixed derivatives and moving angular evaluations. -/
def T_e_5_inverse_defect_jets_v5 : Prop :=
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
    let kp := fun (b : P → (Fin 3 → ℂ) → ℂ) (p : P) =>
      e1PenroseInverse (g p) (E p) (φ p) (Γ p) (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
    let ret := fun b p z => kp b p z - b p z
    let split := fun b (a : Bool) (u : P) =>
      e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (ret b u) a
    let admissible := fun (b : P → (Fin 3 → ℂ) → ℂ) =>
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ O_in)
    ∀ K : Set P, IsCompact K → K ⊆ I →
      ∃ (W : Set P) (d : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < d ∧ d < ε ∧
        (∀ a, e1QuotientBox d (11/10) ⊆ U_in a) ∧
        (∀ b, admissible b →
          (∀ a, AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => split b a w.1 w.2)
            (W ×ˢ e1QuotientBox d (11/10))) ∧
          ∀ u ∈ W, ∀ z ∈ O u false true, z ∈ e1QuotientBox d (11/10) →
            φ u false true z ∈ e1QuotientBox d (11/10) →
            ret b u z = e1QuotientLineTrans (g u) (E u) (φ u) (Γ u) z ^ 6 *
              split b true u (φ u false true z) - split b false u z) ∧
        ∀ p ∈ W, ∀ (N : ℕ) b c, admissible b → admissible c →
        (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
        ∀ z : P → (Fin 3 → ℂ), AnalyticAt ℂ z p → z p ∈ e1QuotientBox d (11/10) →
          (∀ a, h5JetEq N p (fun u => split b a u (z u)) (fun u => split c a u (z u))) ∧
          (z p ∈ O_in → φ p false true (z p) ∈ e1QuotientBox d (11/10) →
            h5JetEq N p (fun u => ret b u (z u)) (fun u => ret c u (z u)) ∧
            h5JetEq N p (fun u => kp b u (z u)) (fun u => kp c u (z u)))

end ProjectiveTwistorEinsteinGerms.Cards
end
