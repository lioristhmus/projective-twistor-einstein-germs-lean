module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- From the same local comparison ray, restart at the moving base
point. A buffered transverse hit identifies this same ray with the
supplied canonical sky's actual hit, through the actual atlas overlap. -/
def T_4_3_moving_subunit_sky_match : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K Tm : ℝ),
    (∀ y : Point, ‖y‖ < ρ → (∀ i j, AnalyticAt ℂ (fun u => g u i j) y) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g R K Tm γ →
    (∀ (y k : Point) (t : ℂ), ‖y‖ < R → ‖k‖ < K → ‖t‖ < Tm → ‖γ y k t‖ < ρ) →
    ∀ (κ : Type) (U : κ → Set (Fin 5 → ℂ)) (O : κ → κ → Set (Fin 5 → ℂ))
      (φ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (lab : κ → Bool × Bool),
      IsHoloAtlas 5 U O φ →
      (∀ j, U j = canonChart R (lab j)) →
      (∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F x).mulVec (nullDir d z)‖ < K) →
      (∀ i j w v, w ∈ U i → v ∈ U j →
        (∃ s τ, canonHitAt F γ Tm (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) v s τ) →
        AtlasSame O φ (i,w) (j,v)) →
      ∀ (i j l : κ) (w v v' : Fin 5 → ℂ) (x k : Point) (a b s τ σ σ' : ℂ),
        let y := hitBase (lab i) w
        let h := canonDir F (lab i) w
        let t := (σ - τ) / a
        w ∈ U i → v ∈ U j → v' ∈ U l →
        ‖τ‖ < Tm → ‖x‖ < R → ‖k‖ < K →
        γ y h τ = x → a • deriv (γ y h) τ = k →
        a ≠ 0 → b ≠ 0 → ‖t‖ < Tm → ‖a*b‖ * (Tm + ‖t‖) < Tm →
        canonHitAt F γ Tm y h (lab j) v b σ →
        canonHitAt F γ Tm x k (lab l) v' s σ' →
        AtlasSame O φ (i,w) (l,v')

end ProjectiveTwistorEinsteinGerms.Cards
