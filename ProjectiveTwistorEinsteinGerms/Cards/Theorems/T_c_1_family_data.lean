module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The initial data of the proof of Lemma C.1 depend holomorphically on a parameter: let
`U ⊆ ℂ^k` be open, `R > 0`, and let `(p, x) ↦ T p x` be jointly holomorphic on `U × D_R^4` with
`‖T p x‖ ≤ M` there. Then `(p, x) ↦ c1DataA ε (T p) x` and `(p, x) ↦ c1DataB ε (T p) x` are
jointly holomorphic on `U × D_{R/16}^4`. -/
def T_c_1_family_data : Prop :=
  ∀ (ε : ℂ) (k : ℕ) (U : Set (Fin k → ℂ)) (R M : ℝ) (T : (Fin k → ℂ) → C1Field),
    IsOpen U → 0 < R →
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => T q.1 q.2) (U ×ˢ c1Polydisc R) →
    (∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖T p x‖ ≤ M) →
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1DataA ε (T q.1) q.2)
        (U ×ˢ c1Polydisc (R / 16)) ∧
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1DataB ε (T q.1) q.2)
        (U ×ˢ c1Polydisc (R / 16))

end ProjectiveTwistorEinsteinGerms.Cards
