module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Contactness of the Hilbert form (manuscript 559–579): under `IsHitFlowData g F γ ρ₀ R K T`
and `r ≤ R`, at every point `w` of the hit chart `canonChart r (e i)` the form
`hilbertForm g F e i w` is nonzero, and `dα` (`formDeriv`) is nondegenerate on its kernel:
a kernel vector `v` with `dα(v, u) = 0` for every kernel vector `u` is zero. -/
def T_4_2_hilbert_nondeg : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r : ℝ) (ι : Type) (e : ι ≃ Bool × Bool),
    IsHitFlowData g F γ ρ₀ R K T → r ≤ R →
    ∀ i, ∀ w ∈ canonChart r (e i), hilbertForm g F e i w ≠ 0 ∧
      ∀ v : Fin 5 → ℂ, hilbertForm g F e i w v = 0 →
        (∀ u : Fin 5 → ℂ, hilbertForm g F e i w u = 0 →
          formDeriv (hilbertForm g F e i) w v u = 0) → v = 0

end ProjectiveTwistorEinsteinGerms.Cards
