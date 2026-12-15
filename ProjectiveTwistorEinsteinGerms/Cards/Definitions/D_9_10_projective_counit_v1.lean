module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

/-! Family predicates on actual projective intersections. The fields and
quantifier order are carried over without adding generation assumptions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section

-- Source declarations from D_9_10_independent_rooted_source_counit_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric

open ActualNonlinearMetricPullback (pullback)

open scoped BigOperators Matrix Topology

def HasSameRootedRetainedIndependentCounitProjective (P : GenerationPresentation)
    (pick : SameRootedSourceSelection P) : Prop :=
    ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (B : H1BoundedIndependentFamilyV2 (α := α) (β := β) a Tin R D L O sites)
      (u : H1PassiveParameterV1 k), u ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
      let Q := O u.1 u.2
      let Λ := L u.1 u.2
      let s : H1PassivePointV1 k := (u,0)
      let x : MPt → MPt := fun _ => 0
      s ∈ B.pointCore ∧ IsIndependentOperatorObjectV2 Λ Q ∧ x 0 = 0 ∧
      ∃ K : H4OriginalRootAtEndpointV1 (α := α) Q 0,
        h4EndpointKeepsRootAtlasV1 B.rootAtlas s K ∧
        let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x :=
          { index := K.atlas.index
            X := K.atlas.X
            V := K.atlas.V
            open_base := K.atlas.open_base
            open_angle := K.atlas.open_angle
            standard := K.atlas.standard
            line := K.atlas.line
            lift := K.atlas.lift
            flat := K.atlas.flat
            flat_iso := K.atlas.flat_iso
            square := K.atlas.square
            angular := K.atlas.angular }
        SameSourceOldStraightening R_old ∧
        SameSourceOldAngularCover R_old ∧
        R_old.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0 ∧
        HasSameRootedIndependentCounitAt P pick Λ Q x R_old

end

end ProjectiveTwistorEinsteinGerms.Cards
end
