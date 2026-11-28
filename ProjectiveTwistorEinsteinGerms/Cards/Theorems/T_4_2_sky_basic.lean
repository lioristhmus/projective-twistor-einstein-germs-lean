module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

open scoped Topology

/-- The sky family is a holomorphic family of well-defined maps of `ℙ¹ × ℙ¹`, injective on
points (Proposition 4.2, manuscript 596): on `‖x‖ < r/5` (all `z ∈ ℂ²`), (1) `(x, z) ↦ Q x a b z` is
holomorphic into the hit chart atlas; (2) for each such `x`, `z ↦ Q x a b z` is holomorphic at
every `z`; (3) its values lie in the chart domains; (4) it is well defined on `ℙ¹ × ℙ¹`;
(5) it is injective on points of `ℙ¹ × ℙ¹`. -/
def T_4_2_sky_basic : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    (∀ a b : Bool, IsAtlasHolOn (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
      ({x : MPt | ‖x‖ < r / 5} ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => skyFamily F γ Tm r e y.1 a b y.2)) ∧
    ∀ x : MPt, ‖x‖ < r / 5 →
      (∀ (a b : Bool) (z : ℂ × ℂ), ∃ j, IsAtlasHolAt (fun i j => hitOverlap F γ Tm r (e i) (e j))
        φ (skyFamily F γ Tm r e x a b) z j) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ),
        (skyFamily F γ Tm r e x a b z).2 ∈ canonChart r (e (skyFamily F γ Tm r e x a b z).1)) ∧
      IsSkyChartCompatible (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
        (skyFamily F γ Tm r e x) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasSame (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
          (skyFamily F γ Tm r e x a b z) (skyFamily F γ Tm r e x a' b' z') →
        P1P1Same a b z a' b' z')

end ProjectiveTwistorEinsteinGerms.Cards
