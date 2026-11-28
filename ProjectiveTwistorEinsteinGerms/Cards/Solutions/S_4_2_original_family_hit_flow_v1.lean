module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_original_family_hit_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Analysis.UniformOriginalEinsteinMetric

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalHorizontalCartanMetric OriginalHorizontalCartanSlice
open OriginalHorizontalMetricDomain OriginalNativeCartanForms OriginalNativeCartanInverse
open UniformOriginalEinsteinMetric UniformNativeCartanFamily
open ActualNonlinearMetricPullback (pullback)
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators

private theorem identityMarkDerivative (f : Point → Point)
    (hf : HasFDerivAt f (ContinuousLinearMap.id ℂ Point) 0) :
    HasFDerivAt f (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
  have he : (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
    apply ContinuousLinearMap.ext
    intro v
    change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
    rw [LinearEquiv.coe_toContinuousLinearEquiv']
    rfl
  rwa [he]

private theorem metricMarkOnRecordBall (r₀ M : ℝ) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (Z q : Record r₀) (hZ : ‖Z‖ ≤ M)
    (hq : q ∈ Metric.ball Z (buildUniformNativeTenSystem r₀ M hr₀ hM).radius) :
    jointMetric (buildUniformNativeTenSystem r₀ M hr₀ hM) (q, 0) = metric := by
  let S := buildUniformNativeTenSystem r₀ M hr₀ hM
  have hdist : ‖q - Z‖ < S.radius := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hq
  have hsum := norm_add_le (q - Z) Z
  rw [sub_add_cancel] at hsum
  have hqM : ‖q‖ ≤ M + 1 := by linarith [S.radius_le_one]
  let τ := uniformTower r₀ (M + 1) hr₀ (by linarith) 10 (fun i => i)
  let C := τ.chart q hqM
  have hθ : jointSliceTheta S (q, 0) = sliceTheta C 0 := by
    unfold jointSliceTheta sliceTheta theta coframe jointCoframe
    rw [τ.chart_columns q hqM]
    rfl
  calc
    jointMetric S (q, 0) = actualMetric C 0 := by
      change metricOfCoframe (jointSliceTheta S (q, 0)) = metricOfCoframe (sliceTheta C 0)
      rw [hθ]
    _ = metric := actualMetric_mark C

private theorem readoutAfterExponential {r₀ M : ℝ}
    (S : UniformOriginalMetricSystem r₀ M) (Z : Record r₀) (hZ : ‖Z‖ ≤ M)
    (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0) (hχ₀ : χ 0 = 0)
    (hχD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hχdet : (pullback χ (actualMetric (S.tenSystem.chart Z hZ)) 0).det ≠ 0)
    (r : ℕ) :
    germRecordPair (scalarField (toFamily r₀ Z)) (pullback χ (actualMetric (S.tenSystem.chart Z hZ))) r =
      freeFields (toFamily r₀ Z) r := by
  let C := S.tenSystem.chart Z hZ
  have hχA (a b : Index) : AnalyticAt ℂ (fun x => actualMetric C x a b) 0 :=
    analyticAt_actualMetric_entry C 0 (Metric.mem_ball_self C.radius_pos) a b
  have hS : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, actualMetric C x a b = actualMetric C x b a :=
    Eventually.of_forall (fun x a b => actualMetric_symmetric C x a b)
  have hJ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index) :
      ActualFullRiemannJets.riemannJet (pullback χ (actualMetric C)) n 0 v =
        ActualFullRiemannJets.riemannJet (actualMetric C) n 0 v := by
    have h := ActualFullJetCoordinateNaturality.riemannJet_marked_origin χ (actualMetric C) 0
      hχ hχ₀ hχA hS hχdet (LinearEquiv.refl ℂ Point) (identityMarkDerivative χ hχD) n v
    change _ = FrameContraction.transform (fun i => Pi.single i (1 : ℂ))
      (ActualFullRiemannJets.riemannJet (actualMetric C) n 0) v at h
    exact h.trans (FrameContraction.transform_identity _ _)
  have hRaw : ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet (pullback χ (actualMetric C))) 0 =
      OriginalHorizontalFreeRecord.actualRaw C := by
    unfold ActualPointMarkedScalarProjection.framedFamily OriginalHorizontalFreeRecord.actualRaw
      OriginalHorizontalFreeRecord.actualTensorFamily
    apply congrArg TensorCurvature.rawOfFamily
    funext n
    apply TensorCurvature.components_injective n
    rw [TensorCurvature.components_tensor, TensorCurvature.components_tensor]
    funext v a b c d
    have hf : FormalFourSlotTransform.four a b c d = ![a, b, c, d] := by
      funext i
      fin_cases i <;> rfl
    change FrameContraction.transform (fun i => Pi.single i (1 : ℂ))
      (ActualFullRiemannJets.riemannJet (pullback χ (actualMetric C)) n 0)
      (Sum.elim v ![a, b, c, d]) = _
    rw [FrameContraction.transform_identity, hf]
    exact hJ n _
  have hΛ : OriginalHorizontalFreeRecord.actualLambda C = scalarField (toFamily r₀ Z) :=
    (S.actualLambda_eq Z hZ).trans (OriginalHorizontalFrameEinstein.evaluation_Lambda r₀ Z)
  unfold germRecordPair
  rw [hRaw, ← hΛ]
  exact S.sourceProjection_eq Z hZ r

theorem S_4_2_original_family_hit_flow_v1 (hExp : T_4_1_family_exponential_joint)
    (hHit : T_4_2_family_hit_flow_data) : T_4_2_original_family_hit_flow := by
  intro r₀ M hr₀ hM
  let S := buildUniformOriginalMetricSystem r₀ M hr₀ hM
  let U : Set (Record r₀) :=
    ⋃ (Z : Record r₀) (_ : ‖Z‖ ≤ M), Metric.ball Z S.tenSystem.radius
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hmem (Z : Record r₀) (hZ : ‖Z‖ ≤ M) : Z ∈ U :=
    Set.mem_iUnion₂.mpr ⟨Z, hZ, Metric.mem_ball_self S.tenSystem.radius_pos⟩
  let g := jointMetric S.tenSystem
  have hg (a b : Index) : AnalyticOnNhd ℂ (fun p => g p a b)
      (U ×ˢ Metric.ball (0 : Point) S.rho) := by
    intro p hp
    obtain ⟨Z, hZ, hpZ⟩ := Set.mem_iUnion₂.mp hp.1
    exact S.joint_analytic_metric_entry Z hZ a b p
      ⟨hpZ, Metric.ball_subset_ball S.rho_le_radius hp.2⟩
  have hb (p : Record r₀ × Point) (hp : p ∈ U ×ˢ Metric.ball (0 : Point) S.rho) :
      (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
        ∀ a b, ‖g p a b‖ ≤ entryBound ∧ ‖(g p)⁻¹ a b‖ ≤ entryBound := by
    obtain ⟨Z, hZ, hpZ⟩ := Set.mem_iUnion₂.mp hp.1
    obtain ⟨_, _, _, _, _, hi, hd, hs, hB⟩ := S.joint_sliceTheta_bounds Z hZ p ⟨hpZ, hp.2⟩
    exact ⟨hs, hd, fun a b => ⟨(hB a b).1, by rw [← hi]; exact (hB a b).2⟩⟩
  have hMark (Z : Record r₀) (hZ : Z ∈ U) : g (Z, 0) = metric := by
    obtain ⟨Y, hY, hZY⟩ := Set.mem_iUnion₂.mp hZ
    exact metricMarkOnRecordBall r₀ M hr₀ hM Y Z hY hZY
  obtain ⟨ρ₀, B, hρ, _, hChart⟩ := hExp S.rho entryBound S.rho_pos
  obtain ⟨χ, hχ, hGA, hEnd⟩ := hChart (Record r₀) U g hU hg hb
  let G : Record r₀ × Point → Matrix Index Index ℂ :=
    fun p => pullback (fun x => χ (p.1, x)) (fun x => g (p.1, x)) p.2
  have hGB (p : Record r₀ × Point) (hp : p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀) :
      (∀ a b, G p a b = G p b a) ∧ (G p).det ≠ 0 ∧
        ∀ a b, ‖G p a b‖ ≤ B ∧ ‖(G p)⁻¹ a b‖ ≤ B := by
    obtain ⟨_, hχp, hd, hbd, _⟩ := (hEnd p.1 hp.1).2.2 p.2 hp.2
    have hSym := (hb (p.1, χ (p.1, p.2)) ⟨hp.1, hχp⟩).1
    exact ⟨ActualNonlinearMetricPullback.pullback_symmetric_at (fun x => χ (p.1, x))
      (fun x => g (p.1, x)) p.2 hSym, hd, hbd⟩
  have hGMark (Z : Record r₀) (hZ : Z ∈ U) : G (Z, 0) = metric := by
    obtain ⟨h0, hD, _⟩ := hEnd Z hZ
    have hj := ActualNonlinearMetricPullback.jacobian_origin (fun x => χ (Z, x))
      (LinearEquiv.refl ℂ Point) (identityMarkDerivative _ hD)
    change pullback (fun x => χ (Z, x)) (fun x => g (Z, x)) 0 = metric
    rw [ActualNonlinearMetricPullback.pullback, hj, OriginalHorizontalNormalCoordinates.identity_frameMatrix,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, h0, hMark Z hZ]
  obtain ⟨R, T, hR, hRT, hRρ, hFlow⟩ := hHit ρ₀ B hρ
  obtain ⟨F, γ, hFA, hγ, hGeo⟩ := hFlow (Record r₀) U G hU hGA hGB hGMark
  refine ⟨ρ₀, R, T, hρ, hR, hRρ, hRT, ?_⟩
  intro P _ _ Ω X hX hXM
  have hmap (p : P × Point) (hp : p.1 ∈ Ω) :
      AnalyticAt ℂ (fun z : P × Point => (X z.1, z.2)) p :=
    ((hX p.1 hp).comp analyticAt_fst).prod analyticAt_snd
  refine ⟨fun p => G (X p.1, p.2), fun p => F (X p.1, p.2), fun p => γ (X p.1, p.2),
    ?_, ?_, ?_, ?_⟩
  · intro a b p hp
    exact AnalyticAt.comp (f := fun z : P × Point => (X z.1, z.2))
      (hGA a b _ ⟨hmem _ (hXM p.1 hp.1), hp.2⟩) (hmap p hp.1)
  · intro a b p hp
    exact AnalyticAt.comp (f := fun z : P × Point => (X z.1, z.2))
      (hFA a b _ ⟨hmem _ (hXM p.1 hp.1), hp.2⟩) (hmap p hp.1)
  · intro p hp
    have hX' : AnalyticAt ℂ (fun z : P × (Point × Point × ℂ) => X z.1) p :=
      AnalyticAt.comp (f := Prod.fst) (g := X) (hX p.1 hp.1) analyticAt_fst
    have hMap : AnalyticAt ℂ (fun z : P × (Point × Point × ℂ) => (X z.1, z.2)) p :=
      hX'.prod analyticAt_snd
    exact AnalyticAt.comp (f := fun z : P × (Point × Point × ℂ) => (X z.1, z.2))
      (g := γ) (x := p) (hγ (X p.1, p.2) ⟨hmem _ (hXM p.1 hp.1), hp.2⟩) hMap
  · intro q hq
    let Z := X q
    have hZ : ‖Z‖ ≤ M := hXM q hq
    have hZU := hmem Z hZ
    let C := S.tenSystem.chart Z hZ
    have hgC : (fun x => g (Z, x)) = actualMetric C :=
      funext (jointMetric_eq S.tenSystem Z hZ)
    obtain ⟨hχ₀, hD, hpt⟩ := hEnd Z hZU
    have hρC : S.rho ≤ C.radius := by
      change S.rho ≤ (S.tenSystem.chart Z hZ).radius
      rw [S.tenSystem.chart_radius Z hZ]
      exact S.rho_le_radius
    refine ⟨⟨hρ, hGMark Z hZU, ?_⟩, hGeo Z hZU, ?_⟩
    · intro x hx
      obtain ⟨hχx, hx', hdet, _, hrad⟩ := hpt x hx
      have hAn (a b : Index) : AnalyticAt ℂ (fun y => G (Z, y) a b) x :=
        AnalyticAt.comp (f := fun y : Point => (Z, y)) (hGA a b _ ⟨hZU, hx⟩)
          (analyticAt_const.prod analyticAt_id)
      have hSym := (hGB (Z, x) ⟨hZU, hx⟩).1
      refine ⟨hAn, hdet, hSym, ?_, hrad⟩
      intro b c
      have hh := ActualRicciCoordinateNaturality.einstein_pullback (fun y => χ (Z, y))
        (actualMetric C) x hχx
        (fun a b => analyticAt_actualMetric_entry C _ (Metric.ball_subset_ball hρC hx') a b)
        (Eventually.of_forall (fun y a b => actualMetric_symmetric C y a b))
        (by rw [← hgC]; exact hdet) _ (S.einstein Z hZ _ hx') b c
      rw [OriginalHorizontalFrameEinstein.evaluation_Lambda, ← hgC] at hh
      exact hh
    · intro r
      have hzero : (0 : Point) ∈ Metric.ball 0 ρ₀ := Metric.mem_ball_self hρ
      have h := readoutAfterExponential S Z hZ (fun y => χ (Z, y))
        (hpt 0 hzero).1 hχ₀ hD (by rw [← hgC]; exact (hpt 0 hzero).2.2.1) r
      rw [← hgC] at h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end ProjectiveTwistorEinsteinGerms.Cards
