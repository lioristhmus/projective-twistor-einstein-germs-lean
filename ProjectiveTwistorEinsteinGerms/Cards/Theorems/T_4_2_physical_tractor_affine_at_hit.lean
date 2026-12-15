module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Internal auxiliary card (Proposition 4.2, tractor transport at the selected hit): for hit
flow data, a tractor transport `P` and a hit transition `φ` with `0 < r ≤ R`, `3r ≤ Tm ≤ T`,
on the hit overlap of charts `e i`, `e j`, the physical tractor transition maps
`X + (t/m) T_i(x)` to `X + (s n/m (t - m τ)) (n⁻¹ T_j(φ x))`, where `s` and `τ` are the hit
speed and hit time, for every pair of chart recalibrations `m, n ∈ ℂˣ` and every `t`. -/
def T_4_2_physical_tractor_affine_at_hit : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T r Tm : ℝ)
    {ι : Type} (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3*r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ → ∀ (i j : ι) (x : Fin 5 → ℂ),
    x ∈ hitOverlap F γ Tm r (e i) (e j) → ∀ (m n : ℂˣ) (t : ℂ),
    (let s := hitSpeed F γ Tm e φ i j x;
    let τ := hitTime F γ Tm e φ i j x;
    (tractorTransition F γ P Tm e φ i j x).mulVec
      (trX + (t / (m : ℂ)) • tractorT e i x) =
      trX + (s * (n : ℂ) / (m : ℂ) * (t - (m : ℂ)*τ)) •
        ((↑n⁻¹ : ℂ) • tractorT e j (φ i j x)))

end ProjectiveTwistorEinsteinGerms.Cards
