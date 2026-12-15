module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_joint_launch_sky_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- The original v10 launch labels have a common analytic inverse near the entire
retained central direction core. Fixed physical angles read the original normalized
sky and the same contact Kodaira covectors on that inverse's open domain. -/
def T_h_1_stored_joint_launch_sky_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a → IsLaunchAnalyticNormalization P a W B → ∀ i : K5Chart,
    let S := H1StoredSkyBaseV1 k × K5Dir
    let Core : Set S := ((a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ {(0 : MPt)}) ×ˢ closedBall 0 1
    let Dom : Set S :=
      ((B.nearby ×ˢ ball (0 : ℂ) B.Tc) ×ˢ ball (0 : MPt) B.D.pointRadius) ×ˢ
        ball (0 : K5Dir) B.D.directionRadius
    let A := h1StoredLaunchMapV1 B i
    let G := h1StoredSkyGraphV1 B i
    let H := fun s : S => (s.1,A s)
    (∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc, ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      A (((p,ε),0),q) = q) ∧
    ∃ (U V : Set S) (J : S → K5Dir),
      IsOpen U ∧ IsOpen V ∧ Core ⊆ U ∧ Core ⊆ V ∧
      U ⊆ Dom ∧ V ⊆ Dom ∧ MapsTo H U V ∧ MapsTo (fun s => (s.1,J s)) V U ∧
      (∀ s ∈ U, J (H s) = s.2) ∧ (∀ s ∈ V, A (s.1,J s) = s.2) ∧ AnalyticOnNhd ℂ J V ∧
      (∀ s ∈ V, match B.ray s.1.1.1 s.1.1.2 with
        | (_, O, phi, alpha, _, Q, _, _, _, _, _) =>
          let y := Q s.1.2 i.2 i.1 (s.2 0,s.2 1)
          AtlasInChart O y i ∧ atlasCoord phi y i = k5Jet1 (fun q => G (s.1,q)) (J s) ∧
          ∀ v : MPt, skyKod phi alpha Q s.1.2 v i.2 i.1 (s.2 0,s.2 1) i =
            fderiv ℂ G (s.1,J s) (((0,v),0) : S)) ∧
      ∀ v : MPt, AnalyticOnNhd ℂ
        (fun s => fderiv ℂ G (s.1,J s) (((0,v),0) : S)) V

end ProjectiveTwistorEinsteinGerms.Cards

end
