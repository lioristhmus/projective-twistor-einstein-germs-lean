module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Joint holomorphy in a parameter is preserved by the operators of the proof of Lemma C.1: let
`U ⊆ ℂ^k` be open and let `(p, x) ↦ g p x` be jointly holomorphic on `U × D_ρ^4`. Then the
coordinate partial derivatives `(p, x) ↦ ∂_a (g p) x`, the `y^1`-primitive
`(p, x) ↦ I_1 (g p) x` and the restriction to the slice `(p, x) ↦ (g p)(0, x^1, x^2, x^3)` are
again jointly holomorphic on `U × D_ρ^4`. -/
def T_c_1_family_ops : Prop :=
  ∀ (k : ℕ) (U : Set (Fin k → ℂ)) (ρ : ℝ) (g : (Fin k → ℂ) → C1Pt → ℂ), IsOpen U →
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (U ×ˢ c1Polydisc ρ) →
      (∀ a : Fin 4, DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1D a (g q.1) q.2)
        (U ×ˢ c1Polydisc ρ)) ∧
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1I1 (g q.1) q.2)
        (U ×ˢ c1Polydisc ρ) ∧
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1Slice (g q.1) q.2)
        (U ×ˢ c1Polydisc ρ)

end ProjectiveTwistorEinsteinGerms.Cards
