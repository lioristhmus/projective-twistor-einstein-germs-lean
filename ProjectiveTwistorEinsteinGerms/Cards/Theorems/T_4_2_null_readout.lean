module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Null vectors of `η = ε ⊗ ε` in a chart of `ℙ(S) × ℙ(S')` (manuscript 596: the null
directions at a point are `ℙ(S) × ℙ(S')`). (i) `λ_a(z₁) ⊗ π_b(z₂)` is `η`-null; (ii) a vector `v`
with `η(v, v) = 0` and nonzero component `(â, b̂)` is that component times
`λ_a(z₁) ⊗ π_b(z₂)` with `z₁ = v^{(ā, b̂)} / v^{(â, b̂)}`, `z₂ = v^{(â, b̄)} / v^{(â, b̂)}`. -/
def T_4_2_null_readout : Prop :=
  (∀ (c : Bool × Bool) (z : ℂ × ℂ), metricPair metric (nullDir c z) (nullDir c z) = 0) ∧
  ∀ (c : Bool × Bool) (v : Point), metricPair metric v v = 0 →
    v (p1Hat c.1, p1Hat c.2) ≠ 0 →
    v = v (p1Hat c.1, p1Hat c.2) • nullDir c
      (v (p1Other c.1, p1Hat c.2) / v (p1Hat c.1, p1Hat c.2),
        v (p1Hat c.1, p1Other c.2) / v (p1Hat c.1, p1Hat c.2))

end ProjectiveTwistorEinsteinGerms.Cards
