module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The canonical ray geometry with unified witnesses (Proposition 4.2, manuscript 555–601).
For every marked Einstein germ `g` there are a frame `F`, a geodesic flow `γ`, a tractor
transport `P` and constants `ρ₀, R, K, T` with `IsHitFlowData g F γ ρ₀ R K T` and
`IsTractorTransportOn Λ g R K T γ P`, such that for every naming `e : ι ≃ Bool × Bool` of the four
charts, with chart radius `R`, time buffer `T` and the chosen hit transitions
`φ = hitTransition F γ T R e`: `φ` satisfies `IsHitTransition`, and the tuple of hit charts
`canonChart R (e i)`, overlaps `hitOverlap`, `φ`, the Hilbert form `hilbertForm g F e`, the
contact transitions `hitContactScale`, the sky family `skyFamily F γ T R e`, the tractor
transitions `tractorTransition F γ P T e φ`, the constant form `tractorChartForm` and the constant
sections `tractorI Λ`, `tractorY`, `tractorT e` is the canonical ray geometry of `g`
(`IsCanonicalRayOf`, with `r = R`, `r₁ = R/5`, `Tm = T`). -/
def T_4_2_ray_canonical : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ),
      IsHitFlowData g F γ ρ₀ R K T ∧ IsTractorTransportOn Λ g R K T γ P ∧
      ∀ (ι : Type) (e : ι ≃ Bool × Bool),
        IsHitTransition F γ T R e (hitTransition F γ T R e) ∧
        IsCanonicalRayOf Λ g
          ((fun i => canonChart R (e i)), (fun i j => hitOverlap F γ T R (e i) (e j)),
            hitTransition F γ T R e, hilbertForm g F e,
            hitContactScale F γ T e (hitTransition F γ T R e), skyFamily F γ T R e,
            tractorTransition F γ P T e (hitTransition F γ T R e), tractorChartForm,
            tractorI Λ, tractorY, tractorT e)

end ProjectiveTwistorEinsteinGerms.Cards
