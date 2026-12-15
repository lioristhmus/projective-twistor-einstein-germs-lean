module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- The free negative record of a jointly holomorphic field has holomorphic
components and one factorial evaluation bound over the entire retained set. -/
def T_7_1_joint_negative_field_bound_v4 : Prop :=
  ∀ {k : ℕ} {Ω K : Set (GenerationParam k)} {ρ : ℝ}
    (ψ : GenerationParam k → Point → (Fin 4 → SpinIndex) → ℂ),
    IsCompact K → K ⊆ Ω → 0 < ρ →
    (∀ i, AnalyticOnNhd ℂ (fun u : GenerationParam k × Point => ψ u.1 u.2 i)
      (Ω ×ˢ ball 0 ρ)) →
    (∀ n a j : ℕ, AnalyticOnNhd ℂ (fun p => residueMinusComp n
      (negMasslessFreeRecord (ψ p) n) a j) Ω) ∧
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ p ∈ K, ∀ r : ℕ,
      residueEvNormMinus r (negMasslessFreeRecord (ψ p) r) ≤
        C * (r.factorial : ℝ) * (R ^ r)⁻¹

end ProjectiveTwistorEinsteinGerms.Cards
