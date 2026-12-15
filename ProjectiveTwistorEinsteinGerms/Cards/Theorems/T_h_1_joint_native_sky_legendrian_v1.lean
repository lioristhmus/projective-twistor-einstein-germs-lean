module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_joint_launch_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology Matrix

/-- The original marked sky on the full parameter and amplitude core has
jointly holomorphic native coordinates, with the fixed central plane and
the Legendrian condition on an open neighbourhood of the entire core. -/
def T_h_1_joint_native_sky_legendrian_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a → IsLaunchAnalyticNormalization P a W B → ∀ i : K5Chart,
    let S := H1StoredSkyBaseV1 k × K5Dir
    let Core : Set S := ((a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ {(0 : MPt)}) ×ˢ closedBall 0 1
    let Dom : Set S :=
      ((B.nearby ×ˢ ball (0 : ℂ) B.Tc) ×ˢ ball (0 : MPt) B.D.pointRadius) ×ˢ
        ball (0 : K5Dir) B.D.directionRadius
    ∃ (V : Set S) (Y : S → P9Pt),
      IsOpen V ∧ Core ⊆ V ∧ V ⊆ Dom ∧ AnalyticOnNhd ℂ Y V ∧
      (∀ s ∈ V, match B.ray s.1.1.1 s.1.1.2 with
        | (_, O, φ, _, _, Q, _, _, _, _, _) =>
          let y := Q s.1.2 i.2 i.1 (s.2 0,s.2 1)
          AtlasInChart O y i ∧ atlasCoord φ y i = Y s) ∧
      (∀ t q, ((t,0),q) ∈ V → Y ((t,0),q) = ![0,0,q 0,0,q 1]) ∧
      ∀ s ∈ V, ∀ w : K5Dir, h2Alpha (p9ToH2Pt (Y s))
        (fderiv ℂ (fun u => p9ToH2Pt (Y (s.1,u))) s.2 w) = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
