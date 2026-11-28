module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Series of time monomials on the polydisc `D_ρ^4`: let
`F_i(x) = α_i (x^0)^{k_i} G_i(0, x^1, x^2, x^3)` with every `G_i` holomorphic on `D_ρ^4`, and
suppose `‖F_i(x)‖ ≤ u_i` on `D_ρ^4` with `∑ u_i < ∞`. Then `S = ∑' i, F_i` is holomorphic on
`D_ρ^4`, and at every point of `D_ρ^4` the series converges to `S`, and `∂_0 S`, `∂_0² S` and
`∂_a² S` (`a ≠ 0`) are the sums of the termwise derivatives
`α_i k_i (x^0)^{k_i - 1} G_i`, `α_i k_i (k_i - 1) (x^0)^{k_i - 2} G_i` and
`α_i (x^0)^{k_i} (∂_a² G_i)(0, x^1, x^2, x^3)`. -/
def T_c_1_time_series : Prop :=
  ∀ (ι : Type) (ρ : ℝ) (α : ι → ℂ) (k : ι → ℕ) (G : ι → C1Pt → ℂ) (u : ι → ℝ),
    (∀ i, DifferentiableOn ℂ (G i) (c1Polydisc ρ)) → Summable u →
    (∀ i, ∀ x ∈ c1Polydisc ρ, ‖α i * x 0 ^ k i * G i (c1AtTime 0 x)‖ ≤ u i) →
      DifferentiableOn ℂ (fun x => ∑' i, α i * x 0 ^ k i * G i (c1AtTime 0 x))
        (c1Polydisc ρ) ∧
      ∀ x ∈ c1Polydisc ρ,
        HasSum (fun i => α i * x 0 ^ k i * G i (c1AtTime 0 x))
          (∑' i, α i * x 0 ^ k i * G i (c1AtTime 0 x)) ∧
        HasSum (fun i => α i * (k i : ℂ) * x 0 ^ (k i - 1) * G i (c1AtTime 0 x))
          (c1D 0 (fun y => ∑' i, α i * y 0 ^ k i * G i (c1AtTime 0 y)) x) ∧
        HasSum (fun i => α i * (k i : ℂ) * ((k i - 1 : ℕ) : ℂ) * x 0 ^ (k i - 1 - 1) *
            G i (c1AtTime 0 x))
          (c1D 0 (c1D 0 (fun y => ∑' i, α i * y 0 ^ k i * G i (c1AtTime 0 y))) x) ∧
        ∀ a : Fin 4, a ≠ 0 →
          HasSum (fun i => α i * x 0 ^ k i * c1D a (c1D a (G i)) (c1AtTime 0 x))
            (c1D a (c1D a (fun y => ∑' i, α i * y 0 ^ k i * G i (c1AtTime 0 y))) x)

end ProjectiveTwistorEinsteinGerms.Cards
