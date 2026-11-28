module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_normal_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_contraction_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Topology
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalHorizontalCartanMetric OriginalHorizontalCartanSlice
open OriginalHorizontalMetricDomain OriginalNativeCartanForms OriginalNativeCartanInverse
open UniformOriginalEinsteinMetric UniformNativeCartanFamily
open ActualNonlinearMetricPullback (pullback)
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped BigOperators

private theorem unorm_identityMarkDerivative (f : Point → Point)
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

private theorem unorm_metricMarkOnRecordBall (r₀ M : ℝ) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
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

private theorem unorm_readoutAfterExponential {r₀ M : ℝ}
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
      hχ hχ₀ hχA hS hχdet (LinearEquiv.refl ℂ Point) (unorm_identityMarkDerivative χ hχD) n v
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

private theorem unorm_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : E → Matrix ι ι ℂ) (x : E) (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ
    (fun i _ => hM (σ i) i))

private theorem unorm_analyticAt_matrixInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : E → Matrix ι ι ℂ) (x : E) (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x)
    (hdet : (M x).det ≠ 0) (a b : ι) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ a b) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  have hAdj : AnalyticAt ℂ (fun y => (M y).adjugate a b) x := by
    simp_rw [Matrix.adjugate_apply]
    apply unorm_analyticAt_det
    intro i j
    by_cases hib : i = b
    · simp only [Matrix.updateRow_apply, hib, ite_true]
      exact analyticAt_const
    · simpa only [Matrix.updateRow_apply, hib, ite_false] using hM i j
  exact ((unorm_analyticAt_det M x hM).fun_inv hdet).fun_mul hAdj

private theorem unorm_fderiv_zero_of_normal {Λ : ℂ} {g : MetricField} {ρ : ℝ}
    (hNorm : IsMarkedNormalEinsteinOn Λ g ρ) (b c : Index) :
    fderiv ℂ (fun y => g y b c) 0 = 0 := by
  obtain ⟨hρ, h0, hBall⟩ := hNorm
  have hg0 : ∀ i j, AnalyticAt ℂ (fun y => g y i j) 0 := (hBall 0 (Metric.mem_ball_self hρ)).1
  have hdet0 : (g 0).det ≠ 0 := (hBall 0 (Metric.mem_ball_self hρ)).2.1
  have hSymGerm : ∀ᶠ y in 𝓝 (0 : Point), ∀ i j, g y i j = g y j i := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with y hy
    exact (hBall y hy).2.2.1
  have hRadGerm : ∀ᶠ y in 𝓝 (0 : Point), ∀ m : Index,
      (∑ a : Index, ∑ b' : Index,
        connection g (ordinaryMetricInverse g) y a b' m * y a * y b') = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with y hy
    exact (hBall y hy).2.2.2.2
  have hMarked : FormalNormalMetric.IsMarkedMetric (ActualMarkedMetricTaylor.matrixTaylor g hg0) := by
    refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric g hg0 hSymGerm, ?_⟩
    rw [ActualMarkedMetricTaylor.matrixTaylor_value, h0, ActualMarkedMetricTaylor.metricOver_complex]
  have hGeo : FormalNormalMetric.GeodesicNormal (ActualMarkedMetricTaylor.matrixTaylor g hg0) :=
    ActualRadialNormalBridge.geodesicNormal_of_actual_radial g hg0 hdet0 hSymGerm hRadGerm
  exact ActualNormalMetricFirstJet.actual_fderiv_zero g hg0 hMarked hGeo b c

theorem S_6_1_uniform_normal_inverse_v1_v1
    (hExp : T_4_1_family_exponential_joint)
    (hHit : T_4_2_family_hit_flow_data)
    (hContr : T_6_1_uniform_contraction_inverse_v1) :
    T_6_1_uniform_normal_inverse_v1 := by
  intro r₀ M hr₀ hM
  let Gsys := buildUniformOriginalMetricSystem r₀ M hr₀ hM
  let S := Gsys.tenSystem
  let U : Set (Record r₀) :=
    ⋃ (Z : Record r₀) (_ : ‖Z‖ ≤ M), Metric.ball Z S.radius
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hmem (Z : Record r₀) (hZ : ‖Z‖ ≤ M) : Z ∈ U :=
    Set.mem_iUnion₂.mpr ⟨Z, hZ, Metric.mem_ball_self S.radius_pos⟩
  let g := jointMetric S
  have hg (a b : Index) : AnalyticOnNhd ℂ (fun p => g p a b)
      (U ×ˢ Metric.ball (0 : Point) Gsys.rho) := by
    intro p hp
    obtain ⟨Z, hZ, hpZ⟩ := Set.mem_iUnion₂.mp hp.1
    exact Gsys.joint_analytic_metric_entry Z hZ a b p
      ⟨hpZ, Metric.ball_subset_ball Gsys.rho_le_radius hp.2⟩
  have hb (p : Record r₀ × Point) (hp : p ∈ U ×ˢ Metric.ball (0 : Point) Gsys.rho) :
      (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
        ∀ a b, ‖g p a b‖ ≤ entryBound ∧ ‖(g p)⁻¹ a b‖ ≤ entryBound := by
    obtain ⟨Z, hZ, hpZ⟩ := Set.mem_iUnion₂.mp hp.1
    obtain ⟨_, _, _, _, _, hi, hd, hs, hB⟩ := Gsys.joint_sliceTheta_bounds Z hZ p ⟨hpZ, hp.2⟩
    exact ⟨hs, hd, fun a b => ⟨(hB a b).1, by rw [← hi]; exact (hB a b).2⟩⟩
  have hMark (Z : Record r₀) (hZ : Z ∈ U) : g (Z, 0) = metric := by
    obtain ⟨Y, hY, hZY⟩ := Set.mem_iUnion₂.mp hZ
    exact unorm_metricMarkOnRecordBall r₀ M hr₀ hM Y Z hY hZY
  obtain ⟨ρ₀, B, hρ, _, hChart⟩ := hExp Gsys.rho entryBound Gsys.rho_pos
  obtain ⟨χ0, hχ0, hGA0, hEnd⟩ := hChart (Record r₀) U g hU hg hb
  let G0 : Record r₀ × Point → Matrix Index Index ℂ :=
    fun p => pullback (fun x => χ0 (p.1, x)) (fun x => g (p.1, x)) p.2
  have hGB0 (p : Record r₀ × Point) (hp : p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀) :
      (∀ a b, G0 p a b = G0 p b a) ∧ (G0 p).det ≠ 0 ∧
        ∀ a b, ‖G0 p a b‖ ≤ B ∧ ‖(G0 p)⁻¹ a b‖ ≤ B := by
    obtain ⟨_, hχp, hd, hbd, _⟩ := (hEnd p.1 hp.1).2.2 p.2 hp.2
    have hSym := (hb (p.1, χ0 (p.1, p.2)) ⟨hp.1, hχp⟩).1
    exact ⟨ActualNonlinearMetricPullback.pullback_symmetric_at (fun x => χ0 (p.1, x))
      (fun x => g (p.1, x)) p.2 hSym, hd, hbd⟩
  have hGMark0 (Z : Record r₀) (hZ : Z ∈ U) : G0 (Z, 0) = metric := by
    obtain ⟨h0, hD, _⟩ := hEnd Z hZ
    have hj := ActualNonlinearMetricPullback.jacobian_origin (fun x => χ0 (Z, x))
      (LinearEquiv.refl ℂ Point) (unorm_identityMarkDerivative _ hD)
    change pullback (fun x => χ0 (Z, x)) (fun x => g (Z, x)) 0 = metric
    rw [ActualNonlinearMetricPullback.pullback, hj, OriginalHorizontalNormalCoordinates.identity_frameMatrix,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, h0, hMark Z hZ]
  have hB0 : 0 ≤ B := by
    have h0U : (0 : Record r₀) ∈ U := hmem 0 (by rw [norm_zero]; exact hM)
    have h00 := ((hGB0 (0, 0) ⟨h0U, Metric.mem_ball_self hρ⟩).2.2 (0, 0) (0, 0)).1
    exact (norm_nonneg _).trans h00
  obtain ⟨R, T, hR, hRT, hRρ, hFlow⟩ := hHit ρ₀ B hρ
  obtain ⟨F0, γ0, hFA0, hγ0, hGeo0⟩ := hFlow (Record r₀) U G0 hU hGA0 hGB0 hGMark0
  -- Uniform contraction inverse for χ0 on ball 0 rExp'
  let rLip : ℝ := min (ρ₀ / 4) (ρ₀ ^ 2 / (64 * (max (Gsys.rho + ρ₀) 0 + 1)))
  have hrLip : 0 < rLip := by dsimp [rLip]; positivity
  let rExp : ℝ := min rLip (min R Gsys.rho)
  have hrExp : 0 < rExp := lt_min hrLip (lt_min hR Gsys.rho_pos)
  have hrExpρ₀ : rExp ≤ ρ₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  have hrExpR : rExp ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hrExpSlice : rExp ≤ Gsys.rho := (min_le_right _ _).trans (min_le_right _ _)
  have hχ0AnExp : AnalyticOnNhd ℂ χ0 (U ×ˢ Metric.ball (0 : Point) rExp) :=
    hχ0.mono (fun _ hp => ⟨hp.1, Metric.ball_subset_ball hrExpρ₀ hp.2⟩)
  have hχ0Lip : ∀ Z ∈ U, ∀ x ∈ Metric.ball (0 : Point) rExp,
      ‖fderiv ℂ (fun z => χ0 (Z, z)) x - ContinuousLinearMap.id ℂ Point‖ ≤ 1 / 2 := by
    intro Z hZ x hx
    let φ : Point → Point := fun z => χ0 (Z, z) - z
    have hφAn : AnalyticOnNhd ℂ φ (Metric.ball (0 : Point) ρ₀) := fun z hz =>
      ((hχ0 (Z, z) ⟨hZ, hz⟩).comp (analyticAt_const.prod analyticAt_id)).sub analyticAt_id
    have hφBnd : ∀ z ∈ Metric.ball (0 : Point) ρ₀, ‖φ z‖ ≤ Gsys.rho + ρ₀ := by
      intro z hz
      have hχz : ‖χ0 (Z, z)‖ < Gsys.rho := by
        simpa only [Metric.mem_ball, dist_zero_right] using ((hEnd Z hZ).2.2 z hz).2.1
      have hzN : ‖z‖ < ρ₀ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
      dsimp [φ]
      exact (norm_sub_le _ _).trans (by linarith)
    have hφD0 : fderiv ℂ φ 0 = 0 := by
      have hD : HasFDerivAt φ (ContinuousLinearMap.id ℂ Point - ContinuousLinearMap.id ℂ Point) 0 :=
        (hEnd Z hZ).2.1.sub (hasFDerivAt_id (0 : Point))
      simpa only [sub_self] using hD.fderiv
    have hB := hContr.1 Point ρ₀ (Gsys.rho + ρ₀) φ hρ hφAn hφBnd hφD0 x
      (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hEq : fderiv ℂ φ x =
        fderiv ℂ (fun z => χ0 (Z, z)) x - ContinuousLinearMap.id ℂ Point := by
      have hSlice : DifferentiableAt ℂ (fun z => χ0 (Z, z)) x :=
        ((hχ0AnExp (Z, x) ⟨hZ, hx⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      exact (hSlice.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
    rwa [← hEq]
  obtain ⟨ψ0, hψ0An, hψ0Props⟩ :=
    hContr.2 (Record r₀) Point U rExp χ0 hU hrExp hχ0AnExp (fun Z hZ => (hEnd Z hZ).1) hχ0Lip
  let rInv : ℝ := rExp / 4
  let rNorm : ℝ := rExp / 8
  have hrInv : 0 < rInv := by dsimp [rInv]; positivity
  have hrNorm : 0 < rNorm := by dsimp [rNorm]; positivity
  refine ⟨ρ₀, B, R, T, rNorm, rInv, hρ, hB0, hR, hRρ, hRT,
    hrNorm, by dsimp [rNorm]; linarith, hrInv, by dsimp [rInv]; linarith, ?_⟩
  intro Q _ _ _ Ω Z hΩ hZ hZM
  have hMap (p : Q × Point) (hp : p.1 ∈ Ω) :
      AnalyticAt ℂ (fun w : Q × Point => (Z w.1, w.2)) p :=
    ((hZ p.1 hp).comp analyticAt_fst).prod analyticAt_snd
  let χ : Q × Point → Point := fun p => χ0 (Z p.1, p.2)
  let ψ : Q × Point → Point := fun p => ψ0 (Z p.1, p.2)
  let G : Q × Point → Matrix Index Index ℂ := fun p => G0 (Z p.1, p.2)
  let F : Q × Point → Matrix Index Index ℂ := fun p => F0 (Z p.1, p.2)
  let γ : Q × (Point × Point × ℂ) → Point := fun p => γ0 (Z p.1, p.2)
  have hχAn : AnalyticOnNhd ℂ χ (Ω ×ˢ Metric.ball (0 : Point) ρ₀) := fun p hp =>
    AnalyticAt.comp (g := χ0) (f := fun w : Q × Point => (Z w.1, w.2))
      (hχ0 (Z p.1, p.2) ⟨hmem _ (hZM p.1 hp.1), hp.2⟩) (hMap p hp.1)
  have hψAn : AnalyticOnNhd ℂ ψ (Ω ×ˢ Metric.ball (0 : Point) rInv) := fun p hp =>
    AnalyticAt.comp (g := ψ0) (f := fun w : Q × Point => (Z w.1, w.2))
      (hψ0An (Z p.1, p.2) ⟨hmem _ (hZM p.1 hp.1), hp.2⟩) (hMap p hp.1)
  have hGAn : ∀ a b, AnalyticOnNhd ℂ (fun p => G p a b) (Ω ×ˢ Metric.ball (0 : Point) ρ₀) :=
    fun a b p hp => AnalyticAt.comp (g := fun v => G0 v a b) (f := fun w : Q × Point => (Z w.1, w.2))
      (hGA0 a b (Z p.1, p.2) ⟨hmem _ (hZM p.1 hp.1), hp.2⟩) (hMap p hp.1)
  have hGInvAn : ∀ a b, AnalyticOnNhd ℂ (fun p => (G p)⁻¹ a b) (Ω ×ˢ Metric.ball (0 : Point) ρ₀) :=
    fun a b p hp => unorm_analyticAt_matrixInv G p (fun i j => hGAn i j p hp)
      (hGB0 (Z p.1, p.2) ⟨hmem _ (hZM p.1 hp.1), hp.2⟩).2.1 a b
  have hFAn : ∀ a b, AnalyticOnNhd ℂ (fun p => F p a b) (Ω ×ˢ Metric.ball (0 : Point) R) :=
    fun a b p hp => AnalyticAt.comp (g := fun v => F0 v a b) (f := fun w : Q × Point => (Z w.1, w.2))
      (hFA0 a b (Z p.1, p.2) ⟨hmem _ (hZM p.1 hp.1), hp.2⟩) (hMap p hp.1)
  have hFInvAn : ∀ a b, AnalyticOnNhd ℂ (fun p => (F p)⁻¹ a b) (Ω ×ˢ Metric.ball (0 : Point) R) := by
    intro a b p hp
    have hDetF : (F p).det ≠ 0 := by
      have hHF := hGeo0 (Z p.1) (hmem _ (hZM p.1 hp.1))
      have hOrth := (hHF.2.2.2.2.2.1.2 p.2 hp.2).2.1
      have hL : (metric * (F p).transpose * G p) * F p = 1 := by
        calc (metric * (F p).transpose * G p) * F p
            = metric * ((F p).transpose * G p * F p) := by simp [Matrix.mul_assoc]
          _ = metric * metric := by rw [hOrth]
          _ = 1 := metric_mul_self
      exact (Matrix.isUnit_det_of_left_inverse hL).ne_zero
    exact unorm_analyticAt_matrixInv F p (fun i j => hFAn i j p hp) hDetF a b
  have hγAn : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R 5 T) := fun p hp =>
    AnalyticAt.comp (g := γ0) (f := fun w : Q × (Point × Point × ℂ) => (Z w.1, w.2))
      (hγ0 (Z p.1, p.2) ⟨hmem _ (hZM p.1 hp.1), hp.2⟩)
      (((hZ p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
  refine ⟨χ, ψ, G, F, γ, hχAn, hψAn, hGAn, hGInvAn, hFAn, hFInvAn, hγAn,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Uniform L^∞ bounds
  · intro q hq x hx
    have h := ((hEnd (Z q) (hmem _ (hZM q hq))).2.2 x hx).2.1
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using h : ‖χ (q, x)‖ < Gsys.rho).le
  · intro q hq y hy
    have h := ((hψ0Props (Z q) (hmem _ (hZM q hq))).2.2.1 y hy).2.1
    have hlt : ‖ψ (q, y)‖ < rExp / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using h
    linarith
  · intro q hq x hx a b
    exact (hGB0 (Z q, x) ⟨hmem _ (hZM q hq), hx⟩).2.2 a b
  · intro q hq x hx a b
    have hId := (hGeo0 (Z q) (hmem _ (hZM q hq))).2.2.2.2.2.2.2.2.2.2.1 x
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx) a b
    have hone : ‖(1 : Matrix Index Index ℂ) a b‖ ≤ 1 := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    have h1 : ‖F (q, x) a b‖ ≤ ‖F (q, x) a b - (1 : Matrix Index Index ℂ) a b‖ +
        ‖(1 : Matrix Index Index ℂ) a b‖ := by
      have heq := sub_add_cancel (F (q, x) a b) ((1 : Matrix Index Index ℂ) a b)
      calc ‖F (q, x) a b‖ = ‖(F (q, x) a b - (1 : Matrix Index Index ℂ) a b) +
            (1 : Matrix Index Index ℂ) a b‖ := congrArg norm heq.symm
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖(F (q, x))⁻¹ a b‖ ≤ ‖(F (q, x))⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ +
        ‖(1 : Matrix Index Index ℂ) a b‖ := by
      have heq := sub_add_cancel ((F (q, x))⁻¹ a b) ((1 : Matrix Index Index ℂ) a b)
      calc ‖(F (q, x))⁻¹ a b‖ = ‖((F (q, x))⁻¹ a b - (1 : Matrix Index Index ℂ) a b) +
            (1 : Matrix Index Index ℂ) a b‖ := congrArg norm heq.symm
        _ ≤ _ := norm_add_le _ _
    exact ⟨by linarith [hId.1], by linarith [hId.2]⟩
  · intro q hq u hu
    have hStay := (hGeo0 (Z q) (hmem _ (hZM q hq))).2.2.2.2.2.2.2.2.1 u.1 u.2.1 u.2.2
      hu.1 hu.2.1 hu.2.2
    exact hStay.le
  -- Pointwise geometric properties
  · intro q hq hZq
    let Zq := Z q
    have hZU : Zq ∈ U := hmem Zq hZq
    let C := S.chart Zq hZq
    have hgC : (fun x => g (Zq, x)) = actualMetric C := funext (jointMetric_eq S Zq hZq)
    obtain ⟨hχ₀, hDχ, hpt⟩ := hEnd Zq hZU
    obtain ⟨hψ₀, hDψ, hψR, hψL⟩ := hψ0Props Zq hZU
    have hρC : Gsys.rho ≤ C.radius := by
      change Gsys.rho ≤ (S.chart Zq hZq).radius
      rw [S.chart_radius Zq hZq]
      exact Gsys.rho_le_radius
    have hNormal : IsMarkedNormalEinsteinOn (scalarField (toFamily r₀ Zq)) (fun x => G (q, x)) ρ₀ := by
      refine ⟨hρ, hGMark0 Zq hZU, ?_⟩
      intro x hx
      obtain ⟨hχx, hx', hdet, _, hrad⟩ := hpt x hx
      have hAn (a b : Index) : AnalyticAt ℂ (fun y => G (q, y) a b) x :=
        AnalyticAt.comp (f := fun y : Point => (Zq, y)) (hGA0 a b _ ⟨hZU, hx⟩)
          (analyticAt_const.prod analyticAt_id)
      have hSym := (hGB0 (Zq, x) ⟨hZU, hx⟩).1
      refine ⟨hAn, hdet, hSym, ?_, hrad⟩
      intro b c
      have hh := ActualRicciCoordinateNaturality.einstein_pullback (fun y => χ0 (Zq, y))
        (actualMetric C) x hχx
        (fun a b => analyticAt_actualMetric_entry C _ (Metric.ball_subset_ball hρC hx') a b)
        (Eventually.of_forall (fun y a b => actualMetric_symmetric C y a b))
        (by rw [← hgC]; exact hdet) _ (Gsys.einstein Zq hZq _ hx') b c
      rw [OriginalHorizontalFrameEinstein.evaluation_Lambda, ← hgC] at hh
      exact hh
    refine ⟨hχ₀, hDχ, hψ₀, hDψ hDχ, ?_, ?_, ?_, hNormal,
      fun b c => unorm_fderiv_zero_of_normal hNormal b c, hGeo0 Zq hZU, ?_⟩
    · intro y hy
      obtain ⟨_, hBall, hEq⟩ := hψR y hy
      exact ⟨Metric.ball_subset_ball (by linarith) hBall, hEq⟩
    · intro x hx
      exact hψL x hx
    · intro x hx
      refine ⟨(hpt x hx).2.1, ?_⟩
      change pullback (fun z => χ0 (Zq, z)) (fun z => g (Zq, z)) x = _
      rw [hgC]
    · intro r
      have hzero : (0 : Point) ∈ Metric.ball 0 ρ₀ := Metric.mem_ball_self hρ
      have h := unorm_readoutAfterExponential Gsys Zq hZq (fun y => χ0 (Zq, y))
        (hpt 0 hzero).1 hχ₀ hDχ (by rw [← hgC]; exact (hpt 0 hzero).2.2.1) r
      change germPlusRecord _ (pullback (fun y => χ0 (Zq, y)) (fun y => g (Zq, y))) r = _ ∧
        germMinusRecord _ (pullback (fun y => χ0 (Zq, y)) (fun y => g (Zq, y))) r = _
      rw [hgC]
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end ProjectiveTwistorEinsteinGerms.Cards
