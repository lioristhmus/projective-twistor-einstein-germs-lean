module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A specified transverse change of cut through the central base of
the actual canonical flow. The change produces a true hit throughout
a neighbourhood and retains the scale of its central velocity. -/
def T_4_3_local_cross_hit : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ r K Tm : ℝ),
    0 < r → 0 < Tm → IsRadialFrameOn g r F → IsGeodesicFlowOn g r K Tm γ →
    (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ) →
    (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F x).mulVec (nullDir d z)‖ < K) →
    ∀ (c d : Bool × Bool) (w₀ : Fin 5 → ℂ),
      let p := (p1Hat d.1,p1Hat d.2)
      let k₀ := canonDir F c w₀
      w₀ ∈ canonChart r c → hitBase c w₀ = 0 → k₀ p ≠ 0 →
      ‖k₀ (p1Other d.1,p1Hat d.2) / k₀ p‖ < 2 →
      ‖k₀ (p1Hat d.1,p1Other d.2) / k₀ p‖ < 2 →
      ∃ (σ b : (Fin 5 → ℂ) → ℂ) (w' : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
        σ w₀ = 0 ∧ b w₀ = k₀ p ∧ ContinuousAt σ w₀ ∧ ContinuousAt b w₀ ∧
        ∀ᶠ w in 𝓝 w₀, w ∈ canonChart r c ∧ w' w ∈ canonChart r d ∧ b w ≠ 0 ∧
          canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d (w' w) (b w) (σ w)

end ProjectiveTwistorEinsteinGerms.Cards
