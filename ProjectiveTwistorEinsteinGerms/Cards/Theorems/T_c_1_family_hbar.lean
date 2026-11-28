module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The wave series of the proof of Lemma C.1 depends holomorphically on a parameter: let
`ε = ±1`, `U ⊆ ℂ^k` open, `R > 0`, and let `(p, x) ↦ T p x`, `(p, x) ↦ c1DataA ε (T p) x` and
`(p, x) ↦ c1DataB ε (T p) x` be jointly holomorphic on `U × D_R^4` with `‖T p x‖ ≤ M`,
`‖c1DataA ε (T p) x‖ ≤ N₁`, `‖c1DataB ε (T p) x‖ ≤ N₂` there. Then
`(p, x) ↦ c1HBar ε (T p) x` is jointly holomorphic on `U × D_{R/256}^4`. -/
def T_c_1_family_hbar : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (k : ℕ) (U : Set (Fin k → ℂ)) (R M N₁ N₂ : ℝ) (T : (Fin k → ℂ) → C1Field),
      IsOpen U → 0 < R →
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => T q.1 q.2) (U ×ˢ c1Polydisc R) →
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1DataA ε (T q.1) q.2)
        (U ×ˢ c1Polydisc R) →
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1DataB ε (T q.1) q.2)
        (U ×ˢ c1Polydisc R) →
      (∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖T p x‖ ≤ M) →
      (∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖c1DataA ε (T p) x‖ ≤ N₁) →
      (∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖c1DataB ε (T p) x‖ ≤ N₂) →
        DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1HBar ε (T q.1) q.2)
          (U ×ˢ c1Polydisc (R / 256))

end ProjectiveTwistorEinsteinGerms.Cards
