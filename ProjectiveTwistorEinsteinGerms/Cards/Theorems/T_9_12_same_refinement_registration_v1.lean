module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


/-- A tautological restriction of calibrated atlas charts transports the
recovered metric, including both differentiated angular expressions.  On
the common Cartan disk, it therefore reads the actual scaled two records
via the original ray comparison. -/
def T_9_12_same_refinement_registration_v1 : Prop :=
  ∀ {ι κ : Type} (X : CalibratedAffineTuple ι) (H : CalibratedAffineTuple κ)
    (ref : κ → ι) (d : ℝ), 0 < d →
    IsHoloAtlas 5 H.U H.O H.phi →
    (∀ i, H.alpha i = X.alpha (ref i)) →
    (∀ x a b z i, H.tau x a b z i = X.tau x a b z (ref i)) →
    (∀ a b, IsAtlasHolOn H.O H.phi (ball (0 : MPt) d ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => H.Q y.1 a b y.2)) →
    (∀ x ∈ ball (0 : MPt) d, ∀ a b z i, AtlasInChart H.O (H.Q x a b z) i →
      AtlasInChart X.O (X.Q x a b z) (ref i) ∧
      atlasCoord H.phi (H.Q x a b z) i = atlasCoord X.phi (X.Q x a b z) (ref i)) →
    ∀ g : MetricField, CalibratedAffineRecovers X g →
      CalibratedAffineRecovers H g ∧
      ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
        {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
        IsCartanGenerationWitness P a W →
        IsLaunchAnalyticNormalization P a W B →
        ∀ p ∈ B.nearby, ∀ t ∈ closedBall (0 : ℂ) B.Tc,
          RayRecoversT (B.ray p t) g → IsMarkedEinsteinGerm (t * a.label p) g →
          IsFixedMarkIsometryVia (RayHom.base (B.comparison p t)) g (W.metric p t) ∧
          germPlusRecord (t * a.label p) g = (fun r => t • generationPlus (a.input p) r) ∧
          germMinusRecord (t * a.label p) g = (fun r => t • generationMinus (a.input p) r)

end ProjectiveTwistorEinsteinGerms.Cards
end
