module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_local_slit_projective_calibration_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- A retained fibre of the original bounded independent family supplies
the actual old root atlas and all marked root inputs to the source counit. -/
def T_9_10_retained_original_operator_root_input_v1_projective_v1 : Prop :=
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
      (∀ c, 0 ∈ R_old.X c →
        ∃ (q₀ : ℂ × ℂ) (V' : Set H3ModQ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
          (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
          R_old.V c ⊆ V' ∧
          H1ChosenStraighteningV1 Q 0 (R_old.index c) q₀ V' rZ rTheta phase straight
            (R_old.standard c 0) inv) ∧
      (∀ l m (q : ℂ × ℂ), ∃ c, 0 ∈ R_old.X c ∧
        let τ := Q.modPatch (R_old.index c)
        (l ≠ τ.1 → q.1 ≠ 0) ∧ (m ≠ τ.2 → q.2 ≠ 0) ∧
        let w := p1p1Coord (l,m) τ q
        (![w.1,w.2] : H3ModQ) ∈ R_old.V c) ∧
      R_old.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0

end ProjectiveTwistorEinsteinGerms.Cards

end
