module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

/-- On a fixed background and frame, two short-leaf realizations give the same
joint leaf germs, hit germs and finite jets at every common transverse point.
They agree throughout their common graph and hit boxes and on common opposite
chart overlaps. Every central direction of modulus less than 4/3 lies in
both transverse charts of the indicated sign. The radii and open sets may differ. -/
def T_e_2_same_short_leaf_germs_v5 : Prop :=
  ∀ {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {R₁ r₁ ε₁ R₂ r₂ ε₂ : ℝ}
    {U₁ U₂ : Bool → Set (Fin 3 → ℂ)}
    {O₁ O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ},
    IsE2ShortLeafData g E R₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁ →
    IsE2ShortLeafData g E R₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂ →
    ∀ a : Bool,
      let G₁ := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2
      let G₂ := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₂ a q.1 q.2
      (∀ z ∈ U₁ a ∩ U₂ a,
        G₁ =ᶠ[𝓝 (0,z)] G₂ ∧ H₁ a =ᶠ[𝓝 (e1AlphaSection a z)] H₂ a ∧
        ∀ k : ℕ, h5JetEq k (0,z) G₁ G₂ ∧
          h5JetEq k (e1AlphaSection a z) (H₁ a) (H₂ a)) ∧
      (∀ q ∈ (ball (0 : Fin 2 → ℂ) (2*r₁) ∩ ball 0 (2*r₂)) ×ˢ (U₁ a ∩ U₂ a),
        G₁ =ᶠ[𝓝 q] G₂ ∧ ∀ k : ℕ, h5JetEq k q G₁ G₂) ∧
      (∀ p ∈ (ball (0 : Point) r₁ ∩ ball 0 r₂) ×ˢ ball (0 : ℂ) 2,
        H₁ a =ᶠ[𝓝 p] H₂ a ∧ ∀ k : ℕ, h5JetEq k p (H₁ a) (H₂ a)) ∧
      (∀ z ∈ O₁ a (!a) ∩ O₂ a (!a),
        φ₁ a (!a) =ᶠ[𝓝 z] φ₂ a (!a) ∧ ∀ k : ℕ, h5JetEq k z (φ₁ a (!a)) (φ₂ a (!a))) ∧
      (∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ), ![0,0,ζ] ∈ U₁ a ∩ U₂ a) ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ![0,0,ζ] ∈ O₁ false true ∩ O₂ false true

end ProjectiveTwistorEinsteinGerms.Cards
end
