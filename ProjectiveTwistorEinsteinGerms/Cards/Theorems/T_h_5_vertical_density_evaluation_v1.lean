module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_density_evaluation_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Filter Set Matrix
open scoped Topology

/-- The inverse vertical derivative of the supplied compact lift is the marked
physical density frame on every chart of each nearby compact sky. The
projected density-line evaluation on that sky identifies sections with one
scalar. For an auxiliary metric using the same incidence covector, the
velocity-frame conversion uses the square of the auxiliary density. -/
def T_h_5_vertical_density_evaluation_v1 : Prop :=
  ∀ {ι : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (g : MetricField),
    IsCalibratedAffineObject Λ C → CalibratedAffineRecovers C g →
    ∀ᶠ x in 𝓝 (0 : MPt),
      let V := h5VerticalDensityEval C g x
      (∀ a b q i, AtlasInChart C.O (C.Q x a b q) i →
        let Q := fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a b y.2) i
        let τ := fun y : MPt × (ℂ × ℂ) => C.tau y.1 a b y.2 i
        V a b q i ≠ 0 ∧
        AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) => h5VerticalDensityEval C g y.1 a b y.2 i) (x,q) ∧
        ∃! v : MPt × (ℂ × ℂ), fderiv ℂ Q (x, q) v = 0 ∧
          fderiv ℂ τ (x, q) v = 1 ∧ v.1 = V a b q i ∧
          ∀ w : MPt × (ℂ × ℂ), fderiv ℂ Q (x,q) w = 0 →
            w = (fderiv ℂ τ (x,q) w) • v) ∧
      h5IsProjectedDensitySection C g x V ∧
      (∀ S : Bool → Bool → ℂ × ℂ → ι → MPt, h5IsProjectedDensitySection C g x S →
        ∃! c : ℂ, ∀ a b q i, AtlasInChart C.O (C.Q x a b q) i → S a b q i = c • V a b q i) ∧
      ∀ a b q i, AtlasInChart C.O (C.Q x a b q) i →
        ∀ (d : ℂ) (G : Matrix Index Index ℂ) (D : MPt),
        G = d ^ 2 • g x →
        (∀ s : MPt, metricPair G D s = skyKod C.phi C.alpha C.Q x s a b q i) →
        V a b q i = d ^ 2 • D

end ProjectiveTwistorEinsteinGerms.Cards
end
