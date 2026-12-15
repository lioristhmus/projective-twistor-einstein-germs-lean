module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

/-- For an analytic family of physical flows on the given common box, the
hit overlaps are open in the total space. The actual chart map, chosen hit
time and the rank-six frame transition using the given joint transport are
jointly holomorphic there. The velocity radius is that of the given flow. -/
def T_4_2_joint_hit_and_tractor_v5 : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {Ω : Set X} {ρ R K T : ℝ}
    (g F : X × Point → Matrix Index Index ℂ)
    (γ : X × (Point × Point × ℂ) → Point)
    (A : X × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
    IsOpen Ω →
    (∀ a b, AnalyticOnNhd ℂ (fun q => F q a b) (Ω ×ˢ ball 0 R)) →
    AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T) →
    (∀ l m, AnalyticOnNhd ℂ (fun q => A q l m) (Ω ×ˢ flowDom R K T)) →
    (∀ p ∈ Ω, IsHitFlowData (fun x => g (p,x)) (fun x => F (p,x))
      (fun x v t => γ (p,x,v,t)) ρ R K T) →
    ∀ {ι : Type} (e : ι ≃ Bool × Bool) (i j : ι) (p : X), p ∈ Ω →
    ∀ (w : Fin 5 → ℂ),
    let E := fun q x => F (q,x)
    let G := fun q x v t => γ (q,x,v,t)
    let P := fun q x v t => A (q,x,v,t)
    let O := fun q => hitOverlap (E q) (G q) T R (e i) (e j)
    let φ := fun q => hitTransition (E q) (G q) T R e
    w ∈ O p →
    (∀ᶠ y : X × (Fin 5 → ℂ) in 𝓝 (p,w), y.2 ∈ O y.1) ∧
    AnalyticAt ℂ (fun y : X × (Fin 5 → ℂ) => φ y.1 i j y.2) (p,w) ∧
    AnalyticAt ℂ (fun y : X × (Fin 5 → ℂ) =>
      hitTime (E y.1) (G y.1) T e (φ y.1) i j y.2) (p,w) ∧
    ∀ l m, AnalyticAt ℂ (fun y : X × (Fin 5 → ℂ) =>
      tractorTransition (E y.1) (G y.1) (P y.1) T e (φ y.1) i j y.2 l m) (p,w)

end ProjectiveTwistorEinsteinGerms.Cards
