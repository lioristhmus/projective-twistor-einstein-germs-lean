module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_short_chart_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix Classical

/-- Recenter at any retained point using the prescribed tangent frame.
Only original incidence, lift, extension, metric and operator laws near
that point enter the construction. The new metric has the same Einstein
constant. The actual modules and every old slit root are transported by
the displayed affine map, with the original root itself at the identity. -/
def T_9_12_original_local_mark_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (B : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (p : H1PassiveParameterV1 k) (x : MPt), (p,x) ∈ B.base.pointCore →
    let Q := O p.1 p.2
    let Λ := L p.1 p.2
    ∀ W : Set MPt, Thm912OperatorParentV1 Q W → x ∈ W →
    ∀ (Z : Set MPt) (g : MetricField), IsOpen Z → x ∈ Z →
      (∀ a b, IsAtlasHolOn Q.OY Q.phiY (Z ×ˢ Set.univ)
        (fun q : MPt × (ℂ × ℂ) => Q.Q q.1 a b q.2)) →
      (∀ y ∈ Z, IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q y) →
      (∀ y ∈ Z, Thm912LiftAndPairingAtV1 (opToCalibratedAffine Q) g y) →
      h1ProjectiveExtensionOn (opToCalibratedAffine Q) Z →
      (∀ y ∈ Z, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y) →
      (∀ y ∈ Z, ∀ i j, g y i j = g y j i) →
      (∀ y ∈ Z, ∀ i j, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y i j = Λ * g y i j) →
    ∀ e : MPt ≃L[ℂ] MPt,
      let J := LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap
      Jᵀ * g x * J = FixedTangent.metric →
      Thm912RulingsAtV1 (opToCalibratedAffine Q) x J →
      let P := thm912MarkInV1 x e
      let R' := thm912MarkOutV1 x e
      let T := h4ReindexPointV1 Q P
      IsIndependentOperatorObjectV2 Λ Q ∧ h4HasLocalSkyModuleDataV1 Q x ∧
      h4EndpointCanonicalRootFactorsV1 Q x ∧
      (∃ old : H4OriginalRootAtEndpointV1 (α := α) Q x,
        h4EndpointKeepsRootAtlasV1 B.base.rootAtlas (p,x) old) ∧
      P 0 = x ∧ R' x = 0 ∧ Function.LeftInverse R' P ∧ Function.RightInverse R' P ∧
      (∀ z, AnalyticAt ℂ P z ∧ AnalyticAt ℂ R' z) ∧
      (∀ z, HasFDerivAt P (e : MPt →L[ℂ] MPt) z) ∧
      (x = 0 → e = ContinuousLinearEquiv.refl ℂ MPt → P = id ∧ R' = id) ∧
      IsIndependentOperatorObjectV2 Λ T ∧ h4HasLocalSkyModuleDataV1 T 0 ∧
      IsMarkedEinsteinGerm Λ (ActualNonlinearMetricPullback.pullback P g) ∧
      CalibratedAffineRecovers (opToCalibratedAffine T) (ActualNonlinearMetricPullback.pullback P g) ∧
      (∀ᶠ u in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 T u) ∧
      T.Q 0 = Q.Q x ∧ T.tau 0 = Q.tau x ∧ T.modDom 0 = Q.modDom x ∧
      T.modAct 0 = Q.modAct x ∧ T.tauMod 0 = Q.tauMod x ∧ T.coneFrame 0 = Q.coneFrame x ∧
      T.skyFrame 0 = Q.skyFrame x ∧ T.coneLocSys 0 = Q.coneLocSys x ∧
      ∀ old : H4OriginalRootAtEndpointV1 (α := α) Q (P 0),
        ∃ new : H4OriginalRootAtEndpointV1 (α := α) T 0, Thm912ReindexedRootV1 P old new ∧
          (P = id → HEq old new)

end ProjectiveTwistorEinsteinGerms.Cards
end
