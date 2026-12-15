module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- At any designated original point, use the original short normal
frame to reindex the actual operator presentation. The entire H.1
object, its recovered metric, clocks and its original root are obtained
at the new mark. Every normalized analytic reindexing has the same
fibre and retains the given root on every slit. -/
def T_9_12_original_moving_parent_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (B : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (p : H1PassiveParameterV1 k) (x : MPt), (p,x) ∈ B.base.pointCore →
    let Q := O p.1 p.2
    let Λ := L p.1 p.2
    ∀ (W : Set MPt), Thm912OperatorParentV1 Q W → x ∈ W →
    ∀ M : Thm912OriginalMarkV1 Λ Q x,
      IsIndependentOperatorObjectV2 Λ Q ∧ h4HasLocalSkyModuleDataV1 Q x ∧
      h4EndpointCanonicalRootFactorsV1 Q x ∧
      (∃ old : H4OriginalRootAtEndpointV1 (α := α) Q x,
        h4EndpointKeepsRootAtlasV1 B.base.rootAtlas (p,x) old) ∧
      ∃ e : MPt ≃L[ℂ] MPt,
        let P := thm912MarkInV1 x e
        let R' := thm912MarkOutV1 x e
        (e : MPt →L[ℂ] MPt) = (Matrix.toLin' (thm912OriginalFrameV1 M)).toContinuousLinearMap ∧
        P 0 = x ∧ R' x = 0 ∧ Function.LeftInverse R' P ∧ Function.RightInverse R' P ∧
        (∀ z, AnalyticAt ℂ P z ∧ AnalyticAt ℂ R' z) ∧
        (x = 0 → P = id ∧ R' = id) ∧
        (IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 Q P) ∧
          CalibratedAffineRecovers (opToCalibratedAffine (h4ReindexPointV1 Q P))
            (ActualNonlinearMetricPullback.pullback P M.g)) ∧
        ∀ (F : MPt → MPt) (A : FullSpinGroup.Spin), AnalyticAt ℂ F 0 → F 0 = x →
          HasFDerivAt F (Matrix.toLin' (thm912OriginalFrameV1 M *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
          let T := h4ReindexPointV1 Q F
          IsIndependentOperatorObjectV2 Λ T ∧ h4HasLocalSkyModuleDataV1 T 0 ∧
          CalibratedAffineRecovers (opToCalibratedAffine T)
            (ActualNonlinearMetricPullback.pullback F M.g) ∧
          (∀ᶠ u in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 T u) ∧
          T.Q 0 = Q.Q x ∧ T.tau 0 = Q.tau x ∧ T.modDom 0 = Q.modDom x ∧
          T.modAct 0 = Q.modAct x ∧ T.tauMod 0 = Q.tauMod x ∧ T.coneFrame 0 = Q.coneFrame x ∧
          T.skyFrame 0 = Q.skyFrame x ∧ T.coneLocSys 0 = Q.coneLocSys x ∧
          ∀ old : H4OriginalRootAtEndpointV1 (α := α) Q (F 0),
            ∃ new : H4OriginalRootAtEndpointV1 (α := α) T 0, Thm912ReindexedRootV1 F old new ∧
              (F = id → HEq old new)

end ProjectiveTwistorEinsteinGerms.Cards
end
