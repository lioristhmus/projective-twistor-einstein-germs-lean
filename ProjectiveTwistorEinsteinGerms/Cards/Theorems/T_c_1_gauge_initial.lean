module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Initial values of the gauge (manuscript 2981–2986): let `ε = ±1`, `U` open, and `h̄`,
`A`, `B` holomorphic on `U`. Suppose `□ h̄ = −2T` on `U`, that on the slice `x^0 = 0` of `U`
`h̄ = A` and `∂_0 h̄ = B`, and that on this slice the data satisfy
`ε⁻¹ B_0b + ∂_i A_ib = 0` and `−Δ_y A_0b − 2 T_0b + ∂_i B_ib = 0` (spatial `i`). Then
`β_b = ∂^a h̄_ab` and `∂_0 β_b` vanish on the slice `x^0 = 0` of `U`. -/
def T_c_1_gauge_initial : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (U : Set C1Pt) (hb A B T : C1Field), IsOpen U → DifferentiableOn ℂ hb U →
      DifferentiableOn ℂ A U → DifferentiableOn ℂ B U →
      (∀ x ∈ U, ∀ a b, c1Box ε (c1Comp hb a b) x = -2 * T x a b) →
      (∀ x ∈ U, x 0 = 0 → hb x = A x ∧ ∀ a b, c1D 0 (c1Comp hb a b) x = B x a b) →
      (∀ x ∈ U, x 0 = 0 → ∀ b, c1EtaInv ε 0 * B x 0 b +
        ∑ i : Fin 3, c1D i.succ (c1Comp A i.succ b) x = 0) →
      (∀ x ∈ U, x 0 = 0 → ∀ b, -c1LapSpace (c1Comp A 0 b) x - 2 * T x 0 b +
        ∑ i : Fin 3, c1D i.succ (c1Comp B i.succ b) x = 0) →
        ∀ x ∈ U, x 0 = 0 → ∀ b, c1Div ε hb b x = 0 ∧ c1D 0 (c1Div ε hb b) x = 0

end ProjectiveTwistorEinsteinGerms.Cards
