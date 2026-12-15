module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- An actual comparison ray with a smaller nonzero velocity component
at the central base agrees with the given canonical sky on a joint
base and angular neighbourhood. The buffered hit uses the alternate
transverse cut of the same flow. -/
def T_4_3_phase_subunit_sky_match : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ r r₁ K Tm : ℝ),
    0 < r₁ → r₁ ≤ r → 0 < Tm → IsRadialFrameOn g r F → IsGeodesicFlowOn g r K Tm γ →
    (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ) →
    (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F x).mulVec (nullDir d z)‖ < K) →
    ∀ (κ : Type) (U : κ → Set (Fin 5 → ℂ)) (O : κ → κ → Set (Fin 5 → ℂ))
      (φ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (Q : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)) (lab : κ → Bool × Bool),
      IsHoloAtlas 5 U O φ → (∀ i, U i = canonChart r (lab i)) →
      (∀ i j w v, w ∈ U i → v ∈ U j → (AtlasSame O φ (i,w) (j,v) ↔
        ∃ b t, canonHitAt F γ Tm (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) v b t)) →
      (∀ x : MPt, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ), (Q x a b z).2 ∈ U (Q x a b z).1 ∧
        ∃ s τ : ℂ, s ≠ 0 ∧ canonHitAt F γ Tm x
          ((F x).mulVec (nullDir ((p1Normal a z.1).1,(p1Normal b z.2).1)
            ((p1Normal a z.1).2,(p1Normal b z.2).2)))
          (lab (Q x a b z).1) (Q x a b z).2 s τ) →
      ∀ (i j : κ) (z₀ : ℂ × ℂ) (w : MPt × (ℂ × ℂ) → (Fin 5 → ℂ))
        (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (τ : MPt × (ℂ × ℂ) → ℂ),
        let u₀ := ((0 : MPt),z₀)
        let d := lab i
        let e := lab j
        let p := (p1Hat e.1,p1Hat e.2)
        let k₀ := canonDir F d (w u₀)
        hitBase d (w u₀) = 0 → hitDir (w u₀) = D u₀ →
        ‖(D u₀).1‖ < 1 → ‖(D u₀).2‖ < 1 →
        DifferentiableAt ℂ w u₀ → DifferentiableAt ℂ D u₀ → DifferentiableAt ℂ τ u₀ → τ u₀ = 0 →
        k₀ p ≠ 0 → ‖k₀ p‖ < 1 →
        ‖k₀ (p1Other e.1,p1Hat e.2) / k₀ p‖ < 2 →
        ‖k₀ (p1Hat e.1,p1Other e.2) / k₀ p‖ < 2 →
        (∀ᶠ u in 𝓝 u₀, w u ∈ U i ∧ ‖τ u‖ < Tm ∧
          γ (hitBase d (w u)) (canonDir F d (w u)) (τ u) = u.1 ∧
          ∃ c : ℂ, deriv (γ (hitBase d (w u)) (canonDir F d (w u))) (τ u) =
            c • (F u.1).mulVec (nullDir d (D u))) →
        ∀ᶠ u in 𝓝 u₀, AtlasSame O φ (i,w u) (Q u.1 d.1 d.2 (D u))

end ProjectiveTwistorEinsteinGerms.Cards
