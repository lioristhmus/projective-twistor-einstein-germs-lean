module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

/-- A holomorphic operation on the whole overlap that respects an added
passive variable descends to mixed jets even on a moving target. Its output
neighbourhood on the enlarged family may depend on the direction. -/
def T_e_5_passive_interpolation_v5 : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {I W : Set P} {D : Set (Fin 3 → ℂ)} {d : ℝ}
    (L : P → ((Fin 3 → ℂ) → ℂ) → (Fin 3 → ℂ) → ℂ),
    IsOpen I → IsOpen W → W ⊆ I → IsOpen D → 0 < d →
    (∀ b : P → (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ D) →
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => L w.1 (b w.1) w.2)
        (W ×ˢ e1QuotientBox d (11/10))) →
    (∀ p ∈ W, ∀ v : P, ∃ d' : ℝ, 0 < d' ∧
      ∀ B : ℂ × ℂ → (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × (Fin 3 → ℂ) => B w.1 w.2)
        (({t : ℂ | p + t • v ∈ I} ×ˢ univ) ×ˢ D) →
      ∀ z ∈ e1QuotientBox d' (11/10),
        AnalyticAt ℂ (fun u : ℂ × ℂ => L (p + u.1 • v) (B u) z) (0,0)) →
    ∀ p ∈ W, ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ D) →
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => c w.1 w.2) (I ×ˢ D) →
      (∀ z ∈ D, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
      ∀ z : P → (Fin 3 → ℂ), AnalyticAt ℂ z p → z p ∈ e1QuotientBox d (11/10) →
        h5JetEq N p (fun u => L u (b u) (z u)) (fun u => L u (c u) (z u))

end ProjectiveTwistorEinsteinGerms.Cards
end
