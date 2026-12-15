module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_short_chart_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Every H.1 object has an original short chart and an operator parent
near zero. For any given short chart, no further shrink is needed for
calibrated pullback, at any of its points. For designated points in the
supplied operator parent and the point core, this gives the actual
reindexing and the same root, with the same six original chart fields. -/
def T_9_12_original_short_chart_v1_projective_v1 : Prop :=
  (∀ {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι},
    IsIndependentOperatorObjectV2 Λ O →
    (∃ (W : Set MPt) (H : Thm912ShortChartV1 Λ O),
      Thm912OperatorParentV1 O W ∧ H.U ⊆ W ∧ H.phi '' Metric.ball (0 : MPt) H.r ∈ 𝓝 0) ∧
    ∀ H : Thm912ShortChartV1 Λ O,
      j6eCalPullbackAdm Λ (opToCalibratedAffine O) H.g H.hN H.r H.E H.phi H.psi ∧
      ∀ x ∈ H.phi '' Metric.ball (0 : MPt) H.r,
        H.psi x ∈ Metric.ball (0 : MPt) H.r ∧ H.phi (H.psi x) = x) ∧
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
    ∀ H : Thm912ShortChartV1 Λ Q, x ∈ H.phi '' Metric.ball (0 : MPt) H.r →
    ∃ M : Thm912OriginalMarkV1 Λ Q x,
      (M.g = H.g ∧ M.hN = H.hN ∧ M.r = H.r ∧ M.E = H.E ∧ M.phi = H.phi ∧ M.psi = H.psi) ∧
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
