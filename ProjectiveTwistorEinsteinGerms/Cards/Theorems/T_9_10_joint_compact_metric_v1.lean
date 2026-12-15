module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Set Filter
open scoped Topology Matrix

/-- A common physical ball for the decoding of the actual affine objects on a
retained compact parameter set. The agreement with every original recovered
metric is a physical germ at every parameter of the open parameter neighborhood. -/
def T_9_10_joint_compact_metric_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (B K : Set E) (P : Set (E × MPt)) (L : E → ℂ) (C : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)),
    H1RelativeContactSkyCoordinatesV1 B P C Qh → IsCompact K →
    (∀ s ∈ K, (s, (0 : MPt)) ∈ P) → (∀ s ∈ B, IsCalibratedAffineObject (L s) (C s)) →
    ∃ (Ω : Set E) (r : ℝ) (G : E × MPt → Matrix Index Index ℂ),
      let U := Ω ×ˢ Metric.ball (0 : MPt) r
      IsOpen Ω ∧ K ⊆ Ω ∧ 0 < r ∧ U ⊆ P ∧
      (∀ j k, AnalyticOnNhd ℂ (fun p => G p j k) U) ∧
      (∀ p ∈ U, (G p).det ≠ 0 ∧ ∀ j k, G p j k = G p k j) ∧
      ∀ s ∈ Ω, G (s,0) = FixedTangent.metric ∧ CalibratedAffineRecovers (C s) (fun x => G (s,x)) ∧
        ∀ g : MetricField, CalibratedAffineRecovers (C s) g → (fun x => G (s,x)) =ᶠ[𝓝 (0 : MPt)] g

end ProjectiveTwistorEinsteinGerms.Cards

end
