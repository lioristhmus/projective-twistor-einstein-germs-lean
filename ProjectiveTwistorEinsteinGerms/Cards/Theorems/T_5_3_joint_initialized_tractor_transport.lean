module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Internal auxiliary card (moser-field, Checks.JointTractorEvolution.jointInitializedTractorTransport): for a jointly analytic family of hit-flow data there is a jointly analytic tractor transport matrix solving the transport equation for every parameter. -/
def T_5_3_joint_initialized_tractor_transport : Prop :=
  ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q] {Ω : Set Q},
    (IsOpen Ω) →
    ∀ {Λ : Q → ℂ},
    (AnalyticOnNhd ℂ Λ Ω) →
    ∀ {G F : Q × Point → Matrix Index Index ℂ} {γ : Q × (Point × Point × ℂ) → Point} {ρ R K T : ℝ},
    (0 < T) →
    (∀ a b, AnalyticOnNhd ℂ (fun p => G p a b) (Ω ×ˢ Metric.ball (0 : Point) ρ)) →
    (AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T)) →
    (∀ q ∈ Ω, IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
      (fun x k t => γ (q, x, k, t)) ρ R K T) →
    (∃ A : Q × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ l m, AnalyticOnNhd ℂ (fun p => A p l m) (Ω ×ˢ flowDom R K T)) ∧
    ∀ q ∈ Ω, IsTractorTransportOn (Λ q) (fun x => G (q, x)) R K T
      (fun x k t => γ (q, x, k, t)) (fun x k t => A (q, x, k, t)))

end ProjectiveTwistorEinsteinGerms.Cards
