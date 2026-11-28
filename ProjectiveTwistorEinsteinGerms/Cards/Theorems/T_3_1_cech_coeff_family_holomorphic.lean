module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient functional of a holomorphic family is holomorphic in the parameter.
Let `T ⊆ ℂ^k` be open and `F` jointly holomorphic in `(t, p)` on
`T × (overlap of (δ, ρ))`. If the torus of radii `(r, r, s)` lies in the overlap
(`0 < r`, `0 < s`, `r < δ`, `r < δ s`, `s < ρ`, `1/s < ρ`), then for all indices
`t ↦ cechCoeff r s n a h (F t)` is holomorphic on `T`. -/
def T_3_1_cech_coeff_family_holomorphic : Prop :=
  ∀ (k : ℕ) (T : Set (Fin k → ℂ)) (F : (Fin k → ℂ) → CechPt → ℂ) (δ ρ r s : ℝ),
    IsOpen T → 0 < r → 0 < s → r < δ → r < δ * s → s < ρ → s⁻¹ < ρ →
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => F q.1 q.2)
      (T ×ˢ cechOverlapDomain δ ρ) →
    ∀ (n a : ℕ) (h : ℤ), DifferentiableOn ℂ (fun t => cechCoeff r s n a h (F t)) T

end ProjectiveTwistorEinsteinGerms.Cards
