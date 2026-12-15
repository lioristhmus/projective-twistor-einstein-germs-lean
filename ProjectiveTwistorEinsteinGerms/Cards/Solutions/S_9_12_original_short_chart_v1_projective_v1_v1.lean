module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_short_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_moving_parent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
Restrict the original germ once to exhibit a short representative.
On a supplied representative, use its old laws at every point of
the given chart. Transport the Kodaira map and lift by the chain
rule, and compute the numerical label via Ricci naturality in normal
coordinates. No auxiliary comparison needs to reach the given point.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped Topology BigOperators Matrix Classical

private lemma cal_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma cal_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h12 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h12.1, by rw [← h12.2, h1.2, h2.2]⟩

private lemma cal_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι} (hSame : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have h := cal_atlasSame_trans hAt (cal_atlasSame_symm hAt hSame) (⟨hp, rfl⟩ : AtlasSame O φ p (i, atlasCoord φ p i))
  exact ⟨h.1, h.2⟩

private lemma cal_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := cal_atlasInChart_of_same hAt (⟨hk.1.self_of_nhds, rfl⟩ : AtlasSame O φ (g x₀) (k, atlasCoord φ (g x₀) k)) hi
  have hCont : ContinuousAt (fun x => atlasCoord φ (g x) k) x₀ := hk.2.continuousAt
  have hEv : ∀ᶠ x in 𝓝 x₀, AtlasInChart O (g x) k ∧ atlasCoord φ (g x) k ∈ O k i :=
    hk.1.and (hCont.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1))
  refine ⟨hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).1, ?_⟩
  have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) :=
    hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).2.symm
  have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ :=
    (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
  exact hComp.congr_of_eventuallyEq hEq

private lemma cal_atlasMap_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {i : ι}
    (hEx : ∃ k, IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  obtain ⟨k, hk⟩ := hEx
  exact cal_atlasHolAt_inChart hAt hk hi

private lemma cal_skyKod_pullback {ι : Type} {U O φ α Q}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {F : MPt → MPt} {x : MPt} {a b : Bool} {z : ℂ × ℂ} {i : ι}
    (hFD : DifferentiableAt ℂ F x)
    (hHol : ∃ k, IsAtlasHolAt O φ (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2) (F x, z) k)
    (hi : AtlasInChart O (Q (F x) a b z) i) (v : MPt) :
    skyKod φ α (fun u => Q (F u)) x v a b z i =
      skyKod φ α Q (F x) (fderiv ℂ F x v) a b z i := by
  have hQAt := cal_atlasMap_inChart hAt hHol hi
  have hFixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) (F x) := (hasFDerivAt_prodMk_left (F x) z).differentiableAt
  have hQx : DifferentiableAt ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x) := by
    simpa only [Function.comp_def] using hQAt.2.comp (F x) hFixZ
  unfold skyKod
  have hComp : HasFDerivAt (fun u : MPt => atlasCoord φ (Q (F u) a b z) i)
      ((fderiv ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x)).comp (fderiv ℂ F x)) x :=
    hQx.hasFDerivAt.comp x hFD.hasFDerivAt
  rw [hComp.fderiv, ContinuousLinearMap.comp_apply]

private lemma cal_metricPair_pullback (F : MPt → MPt) (g : MetricField) (x v u : MPt) :
    metricPair (ActualNonlinearMetricPullback.pullback F g x) v u =
      metricPair (g (F x)) (fderiv ℂ F x v) (fderiv ℂ F x u) := by
  let J := ActualNonlinearMetricPullback.jacobian F x
  have hJv : J.mulVec v = fderiv ℂ F x v := by
    have h1 := LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
    simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using h1
  have hJu : J.mulVec u = fderiv ℂ F x u := by
    have h1 := LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap u
    simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using h1
  unfold metricPair ActualNonlinearMetricPullback.pullback
  change dotProduct v ((Jᵀ * g (F x) * J).mulVec u) = dotProduct (fderiv ℂ F x v) ((g (F x)).mulVec (fderiv ℂ F x u))
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hJv, hJu]

private lemma ra_jacobian_comp {F G : Point → Point} {x : Point}
    (hF : DifferentiableAt ℂ F (G x)) (hG : DifferentiableAt ℂ G x) :
    jacobian (fun y => F (G y)) x = jacobian F (G x) * jacobian G x := by
  unfold jacobian
  have hd : fderiv ℂ (fun y => F (G y)) x = (fderiv ℂ F (G x)).comp (fderiv ℂ G x) :=
    (hF.hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  rw [hd]
  exact LinearMap.toMatrix'_comp (fderiv ℂ F (G x)).toLinearMap (fderiv ℂ G x).toLinearMap

private lemma ra_pullback_comp {F G : Point → Point} {h : MetricField} {x : Point}
    (hF : DifferentiableAt ℂ F (G x)) (hG : DifferentiableAt ℂ G x) :
    pullback (fun y => F (G y)) h x = pullback G (pullback F h) x := by
  unfold pullback
  rw [ra_jacobian_comp hF hG, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma ra_jacobian_bijective (F : MPt → MPt) (x : MPt) (hJ : IsUnit (jacobian F x).det) :
    Function.Bijective (fderiv ℂ F x) := by
  have hL (v : MPt) : (jacobian F x).mulVec v = fderiv ℂ F x v :=
    LinearMap.toMatrix'_mulVec _ _
  refine ⟨?_, ?_⟩
  · intro u v h
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hJ)
    simpa only [hL] using h
  · intro v
    refine ⟨((jacobian F x)⁻¹).mulVec v, ?_⟩
    rw [← hL, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]

private lemma ra_det_metric : FixedTangent.metric.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)

private lemma ra_vectorMatrix_orth (A : FullSpinGroup.Spin) :
    (FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric * FullSpinGroup.vectorMatrix A =
      FixedTangent.metric := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hcol := FullSpinGroup.metric_columns_preserved A a b
  rw [← hcol, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma ra_metricPair_vectorAction (A : FullSpinGroup.Spin) (u v : Point) :
    metricPair FixedTangent.metric u (FullSpinGroup.vectorAction A v) =
      metricPair FixedTangent.metric (FullSpinGroup.vectorAction A⁻¹ u) v := by
  have horth : (FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric *
      FullSpinGroup.vectorMatrix A⁻¹ = FixedTangent.metric := ra_vectorMatrix_orth A⁻¹
  have h1 : metricPair FixedTangent.metric u (FullSpinGroup.vectorAction A v) =
      dotProduct u ((FixedTangent.metric * FullSpinGroup.vectorMatrix A).mulVec v) := by
    unfold metricPair
    change dotProduct u (FixedTangent.metric.mulVec ((FullSpinGroup.vectorMatrix A).mulVec v)) = _
    rw [Matrix.mulVec_mulVec]
  have h2 : metricPair FixedTangent.metric (FullSpinGroup.vectorAction A⁻¹ u) v =
      dotProduct u (((FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric).mulVec v) := by
    unfold metricPair
    change dotProduct ((FullSpinGroup.vectorMatrix A⁻¹).mulVec u) (FixedTangent.metric.mulVec v) = _
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, h2]
  congr 2
  calc
    FixedTangent.metric * FullSpinGroup.vectorMatrix A
      = ((FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric *
          FullSpinGroup.vectorMatrix A⁻¹) * FullSpinGroup.vectorMatrix A := by rw [horth]
    _ = (FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric *
          (FullSpinGroup.vectorMatrix A⁻¹ * FullSpinGroup.vectorMatrix A) := by
        simp only [Matrix.mul_assoc]
    _ = (FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric := by
        rw [← FullSpinGroup.vectorMatrix_mul, inv_mul_cancel, FullSpinGroup.vectorMatrix_one,
          Matrix.mul_one]

private lemma ra_metricPair_nullDir_eq_rayKodModel (lam π : Fin 2 → ℂ) (v : MPt) :
    metricPair FixedTangent.metric (spinCovector lam π) v = rayKodModel lam π v := by
  unfold metricPair rayKodModel
  simp only [dotProduct, Matrix.mulVec, spinCovector, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have hsym : FixedTangent.metric q p = FixedTangent.metric p q := by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [FixedTangent.metric, epsilonLower]
  rw [hsym]
  ring


private lemma spinKod (A : FullSpinGroup.Spin) (l p : Fin 2 → ℂ) (v : MPt) :
    rayKodModel l p (FullSpinGroup.vectorAction A v) =
      rayKodModel (FullSpinGroup.spinorAction A.1⁻¹ l) (FullSpinGroup.spinorAction A.2⁻¹ p) v := by
  rw [← ra_metricPair_nullDir_eq_rayKodModel, ra_metricPair_vectorAction,
    FullSpinGroup.vectorAction_product_coordinates]
  exact ra_metricPair_nullDir_eq_rayKodModel _ _ _

/-- The germ in original coordinates is exactly the same germ as
the pullback from the given normal metric along ψ ∘ F. -/
private lemma normalRead {Λ : ℂ} {g hN : MetricField} {r : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ F : Point → Point}
    (hn : IsCanonicalNormalChartOf Λ g hN r E φ ψ)
    (hF : AnalyticAt ℂ F 0) (hb : ψ (F 0) ∈ Metric.ball (0 : Point) r)
    (hfix : φ (ψ (F 0)) = F 0) (h0 : pullback F g 0 = FixedTangent.metric) :
    (pullback F g =ᶠ[𝓝 (0 : Point)] pullback (fun u => ψ (F u)) hN) ∧
    IsMarkedEinsteinGerm Λ (pullback (fun u => ψ (F u)) hN) ∧
    ∀ᶠ u in 𝓝 (0 : Point), (pullback F g u).det ≠ 0 := by
  let χ := fun u => ψ (F u)
  have hs := hn.2.2.2.2.2.2.2.2.2.2 _ hb
  have hψ : AnalyticAt ℂ ψ (F 0) := by
    have hp := hs.2.1
    rw [hfix] at hp
    exact hp
  have hg : pullback ψ hN =ᶠ[𝓝 (F 0)] g := by
    have hp := hs.2.2.2.2
    rw [hfix] at hp
    exact hp
  have hχ : AnalyticAt ℂ χ 0 := hψ.comp hF
  have heq : pullback F g =ᶠ[𝓝 (0 : Point)] pullback χ hN := by
    filter_upwards [hF.eventually_analyticAt, hF.continuousAt.tendsto.eventually hψ.eventually_analyticAt,
      hF.continuousAt.tendsto.eventually hg] with u hu hv hw
    dsimp only [χ]
    rw [ra_pullback_comp hv.differentiableAt hu.differentiableAt]
    change (jacobian F u)ᵀ * g (F u) * jacobian F u =
      (jacobian F u)ᵀ * pullback ψ hN (F u) * jacobian F u
    rw [hw]
  have hn0 : pullback χ hN 0 = FixedTangent.metric := heq.self_of_nhds.symm.trans h0
  have hnd : (pullback χ hN 0).det ≠ 0 := by rw [hn0]; exact ra_det_metric
  have hsym : ∀ᶠ y in 𝓝 (χ 0), ∀ p q, hN y p q = hN y q p :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) fun y hy => (hn.1.2.2 y hy).2.2.1
  have hc := ActualDoubleCovariantNaturality.coordinate_hypotheses χ hN 0 hχ
    (hn.1.2.2 _ hb).1 hsym hnd
  refine ⟨heq, ⟨ActualNonlinearMetricPullback.pullback_analytic χ hχ hN (χ 0) rfl
    (hn.1.2.2 _ hb).1, ActualNonlinearMetricPullback.pullback_symmetric_germ χ hχ hN (χ 0) rfl
    hsym, hn0, ?_⟩, ?_⟩
  · filter_upwards [hc, hχ.continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hb)] with u hu hbu
    exact ActualRicciCoordinateNaturality.einstein_pullback χ hN u hu.1 hu.2.1 hu.2.2.1
      hu.2.2.2 Λ (hn.1.2.2 _ hbu).2.2.2.1
  · filter_upwards [heq, hc] with u hu hcu
    rw [hu]
    exact hcu.2.2.2


private lemma onOriginalChart
    (hRay : T_4_2_b_ray_object_exists)
    (hEquiv : T_5_7_calibrated_affine_equivalence_v1)
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    {κ : Type} {Λ : ℂ} {C₂ : CalibratedAffineTuple κ}
    {g₂ hN₂ : MetricField} {r : ℝ} {E₂ : Point → Matrix Index Index ℂ}
    {φ₂ ψ₂ : Point → Point} {W : Set MPt}
    (hObj₂ : IsCalibratedAffineObject Λ C₂)
    (hn : IsCanonicalNormalChartOf Λ g₂ hN₂ r E₂ φ₂ ψ₂)
    (ho : IsOpen W) (hc : Set.MapsTo φ₂ (Metric.ball (0 : MPt) r) W)
    (hHol2 : ∀ a b, IsAtlasHolOn C₂.O C₂.phi (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => C₂.Q p.1 a b p.2))
    (hSky : ∀ x ∈ W, IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x)
    (hLift : ∀ x ∈ W, Thm912LiftAndPairingAtV1 C₂ g₂ x)
    (hExt2 : h1ProjectiveExtensionOn C₂ W)
    (hRul : ∀ b ∈ Metric.ball (0 : MPt) r,
      Thm912RulingsAtV1 C₂ (φ₂ b) (jacobian φ₂ b * E₂ b)) :
    j6eCalPullbackAdm Λ C₂ g₂ hN₂ r E₂ φ₂ ψ₂ := by
  refine ⟨hn, ?_⟩
  intro F A hFAn ha₀Ball hφψ hFD
  let a₀ := ψ₂ (F 0)
  have hF0 : F 0 ∈ W := by
    have h := hc ha₀Ball
    rwa [hφψ] at h
  have hF0Sky : ∀ᶠ x in 𝓝 (F 0), IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hSky x hx)
  have hF0Lift : ∀ᶠ x in 𝓝 (F 0), Thm912LiftAndPairingAtV1 C₂ g₂ x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hLift x hx)
  have hJacF0 : ActualNonlinearMetricPullback.jacobian F 0 =
      (ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hFD.fderiv]
    exact LinearMap.toMatrix'_toLin' _
  have hPb0 : ActualNonlinearMetricPullback.pullback F g₂ 0 = FixedTangent.metric := by
    have hSpec := hn.2.2.2.2.2.2.2.2.2.2 a₀ ha₀Ball
    have hφPb : ActualNonlinearMetricPullback.pullback φ₂ g₂ a₀ = hN₂ a₀ := hSpec.2.2.2.1.self_of_nhds
    have hOrth := (hn.2.1.2 a₀ ha₀Ball).2.1
    unfold ActualNonlinearMetricPullback.pullback at hφPb ⊢
    rw [hJacF0]
    calc ((ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A)ᵀ *
          g₂ (F 0) * ((ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A)
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * ((E₂ a₀)ᵀ * ((ActualNonlinearMetricPullback.jacobian φ₂ a₀)ᵀ *
            g₂ (φ₂ a₀) * ActualNonlinearMetricPullback.jacobian φ₂ a₀) * E₂ a₀) *
            FullSpinGroup.vectorMatrix A := by
          rw [hφψ, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric * FullSpinGroup.vectorMatrix A := by
          rw [hφPb, hOrth]
      _ = FixedTangent.metric := ra_vectorMatrix_orth A
  obtain ⟨hNormalEq, hEin, hdet⟩ := normalRead hn hFAn ha₀Ball hφψ hPb0
  have hJacEv : ∀ᶠ x in 𝓝 (0 : MPt), Function.Bijective (fderiv ℂ F x) := by
    filter_upwards [hdet] with x hx
    exact ra_jacobian_bijective F x (isUnit_iff_ne_zero.mpr
      (ActualLCTransformation.pullback_det_factors F g₂ x hx).1)
  let W_F : Set MPt := {x | AnalyticAt ℂ F x} ∩ F ⁻¹' W
  have hWF_mem : W_F ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem hFAn.eventually_analyticAt
      (hFAn.continuousAt.tendsto.eventually (ho.mem_nhds hF0))
  have hT_F : Tendsto F (𝓝 (0 : MPt)) (𝓝 (F 0)) := hFAn.continuousAt.tendsto
  -- 1. `IsSkyIncidence` for `pb F C₂`
  let Cpb := calibratedAffineBasePullback F C₂
  have hIncPb : IsSkyIncidence Cpb.U Cpb.O Cpb.phi Cpb.alpha Cpb.c Cpb.Q := by
    refine ⟨hObj₂.1.1, hObj₂.1.2.1, ⟨W_F, hWF_mem, fun a b ⟨x, z⟩ ⟨⟨hxAn, hxHol⟩, _⟩ => ?_⟩, ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩
      have hPairD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2)) (x, z) :=
        (hxAn.differentiableAt.comp (x, z) differentiableAt_fst).prodMk differentiableAt_snd
      refine ⟨k, hPairD.continuousAt.tendsto.eventually hk1, ?_⟩
      exact hk2.comp (x, z) hPairD
    · filter_upwards [hT_F.eventually hF0Sky, hFAn.eventually_analyticAt, hJacEv,
        hT_F.eventually (ho.mem_nhds hF0)] with x hSkyx hxAn hxDet hxHol
      obtain ⟨hFinj, hFsurj⟩ := hxDet
      have hKodEq : ∀ v a b z i, AtlasInChart C₂.O (C₂.Q (F x) a b z) i →
          skyKod C₂.phi C₂.alpha (fun u => C₂.Q (F u)) x v a b z i =
            skyKod C₂.phi C₂.alpha C₂.Q (F x) (fderiv ℂ F x v) a b z i :=
        fun v a b z i hi => cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
          (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hi v
      refine ⟨hSkyx.1, hSkyx.2.1, hSkyx.2.2.1, hSkyx.2.2.2.1, ?_, ?_, ?_⟩
      · intro v hv
        have h0 : fderiv ℂ F x v = 0 := hSkyx.2.2.2.2.1 (fderiv ℂ F x v) fun a b z j hj => by
          rw [← hKodEq v a b z j hj]; exact hv a b z j hj
        exact hFinj (h0.trans (map_zero _).symm)
      · intro s hs
        obtain ⟨v', hv'⟩ := hSkyx.2.2.2.2.2.1 s hs
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨v, fun a b z j hj => ?_⟩
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hKodEq v a b z j hj, hv]; exact hv' a b z j hj
      · intro a b z j hj y
        obtain ⟨⟨v', w⟩, hvw⟩ := hSkyx.2.2.2.2.2.2 a b z j hj y
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨(v, w), ?_⟩
        have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hj
        have hPairD : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
          (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
        have hComp : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) a b p.2) j)
            ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) j) (F x, z)).comp
              (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
                (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
          simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) hPairD
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hComp.fderiv]
        change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) j) (F x, z)
          (fderiv ℂ F x v, w) = y
        rw [hv]; exact hvw
  -- 2. `IsCalibratedAffineSkyLift` for `pb F C₂`
  have hLiftPb : IsCalibratedAffineSkyLift Cpb.O Cpb.phi Cpb.c Cpb.Q Cpb.a Cpb.tau := by
    filter_upwards [hT_F.eventually hF0Lift, hFAn.eventually_analyticAt, hJacEv,
      hT_F.eventually (ho.mem_nhds hF0)] with x hLx hxAn hxDet hxHol
    obtain ⟨hFinj, _⟩ := hxDet
    have hPairD : ∀ z, HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
        (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
          (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) := fun z =>
      (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    refine ⟨?_, hLx.2.1, hLx.2.2.1, hLx.2.2.2.1, ?_⟩
    · intro a b z i hi
      exact (hLx.1 a b z i hi).comp (x, z) (hPairD z).differentiableAt
    · intro a b z i hi v w hker hvw
      have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hi
      have hCompQ : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) a b p.2) i)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) i) (F x, z)).comp
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
        simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) (hPairD z)
      have hCompT : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => C₂.tau (F p.1) a b p.2 i)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C₂.tau p.1 a b p.2 i) (F x, z)).comp
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
        simpa only [Function.comp_def] using (hLx.1 a b z i hi).hasFDerivAt.comp (x, z) (hPairD z)
      dsimp only [Cpb, calibratedAffineBasePullback] at hker ⊢
      rw [hCompQ.fderiv] at hker
      change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) i) (F x, z)
        (fderiv ℂ F x v, w) = 0 at hker
      have hvw' : (fderiv ℂ F x v, w) ≠ 0 := fun h0 => hvw (Prod.ext
        (hFinj ((congrArg Prod.fst h0).trans (map_zero _).symm))
        (show w = 0 from congrArg Prod.snd h0))
      rw [hCompT.fderiv]
      exact hLx.2.2.2.2.1 a b z i hi (fderiv ℂ F x v) w hker hvw'
  -- Pairing on ker dq is transported using the same lift and the same metric.
  have hRecPb : CalibratedAffineRecovers Cpb (ActualNonlinearMetricPullback.pullback F g₂) := by
    refine ⟨fun p q => (hEin.1 p q).congr
      (hNormalEq.symm.mono fun x hx => congrFun (congrFun hx p) q), ?_⟩
    filter_upwards [hNormalEq, hEin.2.1, hdet, hT_F.eventually hF0Lift, hFAn.eventually_analyticAt,
      hT_F.eventually (ho.mem_nhds hF0)] with x heq hsym hd hLx hxAn hxHol
    refine ⟨fun p q => by rw [heq]; exact hsym p q, hd, fun ab1 ab2 z i hi v w hker u => ?_⟩
    have hPairD : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
        (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
          (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
      (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 ab1 ab2 (F x, z) ⟨hxHol, mem_univ _⟩) hi
    have hCompQ : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) ab1 ab2 p.2) i)
        ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 p.2) i) (F x, z)).comp
          (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
            (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
      simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) hPairD
    have hCompT : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => C₂.tau (F p.1) ab1 ab2 p.2 i)
        ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C₂.tau p.1 ab1 ab2 p.2 i) (F x, z)).comp
          (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
            (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
      simpa only [Function.comp_def] using (hLx.1 ab1 ab2 z i hi).hasFDerivAt.comp (x, z) hPairD
    dsimp only [Cpb, calibratedAffineBasePullback] at hker ⊢
    rw [hCompQ.fderiv] at hker
    change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 p.2) i) (F x, z)
      (fderiv ℂ F x v, w) = 0 at hker
    rw [cal_metricPair_pullback]
    unfold affineVerticalPairing
    dsimp only [Cpb, calibratedAffineBasePullback]
    rw [hCompT.fderiv, cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
      (hHol2 ab1 ab2 (F x, z) ⟨hxHol, mem_univ _⟩) hi u]
    exact hLx.2.2.2.2.2 ab1 ab2 z i hi (fderiv ℂ F x v) w hker (fderiv ℂ F x u)
  have hMark0Pb : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord Cpb.phi (Cpb.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
        ∀ u : MPt, affineVerticalPairing Cpb 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u := by
    intro ab1 ab2 z i hi v w hker u
    rw [← hPb0]
    exact (hRecPb.2.self_of_nhds.2.2 ab1 ab2 z i hi v w hker u).symm

  -- Only the old unrotated rulings are given. Transport both ordered lines.
  let J := jacobian φ₂ a₀ * E₂ a₀
  have hr : Thm912RulingsAtV1 C₂ (F 0) J := by
    have hr' := hRul a₀ ha₀Ball
    change φ₂ a₀ = F 0 at hφψ
    rw [hφψ] at hr'
    exact hr'
  have hKod : ∀ a b z i, AtlasInChart Cpb.O (Cpb.Q 0 a b z) i →
      ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v a b z i =
        skyKod C₂.phi C₂.alpha C₂.Q (F 0) (J.mulVec (FullSpinGroup.vectorAction A v)) a b z i := by
    intro a b z i hi v
    have hJv : (jacobian F 0).mulVec v = fderiv ℂ F 0 v := LinearMap.toMatrix'_mulVec _ _
    dsimp only [Cpb, calibratedAffineBasePullback]
    rw [cal_skyKod_pullback hObj₂.1.1 hFAn.differentiableAt
      (hHol2 a b (F 0,z) ⟨hF0, mem_univ _⟩) hi v, ← hJv, hJacF0, ← Matrix.mulVec_mulVec]
    rfl
  have hRul1Pb : ∀ (b : Bool) (z2 : ℂ), ∃ pi : Fin 2 → ℂ, pi ≠ 0 ∧
      ∀ (ab1 : Bool) (z1 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ lam : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro b z2
    obtain ⟨pi, hnz, hh⟩ := hr.1 b z2
    refine ⟨FullSpinGroup.spinorAction A.2⁻¹ pi, fun hz => hnz
      ((FullSpinGroup.spinorAction A.2⁻¹).injective (hz.trans (map_zero _).symm)), ?_⟩
    intro a z1 i hi
    obtain ⟨lam, hl⟩ := hh a z1 i hi
    exact ⟨FullSpinGroup.spinorAction A.1⁻¹ lam, fun v => by rw [hKod a b _ i hi v, hl, spinKod]⟩
  have hRul2Pb : ∀ (ab1 : Bool) (z1 : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
      ∀ (b : Bool) (z2 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ pi : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro ab1 z1
    obtain ⟨lam, hnz, hh⟩ := hr.2 ab1 z1
    refine ⟨FullSpinGroup.spinorAction A.1⁻¹ lam, fun hz => hnz
      ((FullSpinGroup.spinorAction A.1⁻¹).injective (hz.trans (map_zero _).symm)), ?_⟩
    intro b z2 i hi
    obtain ⟨pi, hp⟩ := hh b z2 i hi
    exact ⟨FullSpinGroup.spinorAction A.2⁻¹ pi, fun v => by rw [hKod ab1 b _ i hi v, hp, spinKod]⟩
  -- 5. `IsCalibratedAffineProjectiveExt` for `pb F C₂`
  have hExtPb : IsCalibratedAffineProjectiveExt Cpb := by
    obtain ⟨W_F', hWF'sub, hWF'open, h0WF'⟩ := _root_.mem_nhds_iff.mp hFAn.eventually_analyticAt
    let W_pb : Set MPt := W_F' ∩ F ⁻¹' W
    have hContOn : ContinuousOn F W_F' := fun x hx => (hWF'sub hx).continuousAt.continuousWithinAt
    have hDiffOn : DifferentiableOn ℂ F W_F' := fun x hx => (hWF'sub hx).differentiableAt.differentiableWithinAt
    have hWpbOpen' : IsOpen W_pb := hContOn.isOpen_inter_preimage hWF'open ho
    have h0Wpb : (0 : MPt) ∈ W_pb := ⟨h0WF', hF0⟩
    refine ⟨W_pb, hWpbOpen'.mem_nhds h0Wpb, ?_⟩
    intro i zc ab1 ab2 gamma z e f D Sgr hTSG tauRay kappa u0 hu0D hgamW
    let D' : Set ℂ := D ∩ gamma ⁻¹' W_F'
    have hD'open : IsOpen D' := hTSG.2.2.2.1.continuousOn.isOpen_inter_preimage hTSG.2.2.1 hWF'open
    have hu0D' : u0 ∈ D' := ⟨hu0D, hgamW.1⟩
    have hTSG' : IsTangentSkyGraph C₂.O C₂.phi C₂.alpha C₂.Q i zc ab1 ab2 (fun u => F (gamma u)) z e f D' Sgr :=
      ⟨hTSG.1, hTSG.2.1, hD'open,
       fun u hu => (hDiffOn _ hu.2).comp u ((hTSG.2.2.2.1 u hu.1).mono Set.inter_subset_left) (fun _ hy => hy.2),
       hTSG.2.2.2.2.1.mono Set.inter_subset_left,
       hTSG.2.2.2.2.2.1.mono Set.inter_subset_left,
       fun u hu => hTSG.2.2.2.2.2.2 u hu.1⟩
    have hRes := hExt2 i zc ab1 ab2 (fun u => F (gamma u)) z e f D' Sgr hTSG' u0 hu0D' hgamW.2
    refine ⟨hRes.1, hRes.2.1, hRes.2.2.1, fun y1 y2 hy1 hy2 hy1Nz hWNz => ?_⟩
    exact hRes.2.2.2 y1 y2 ⟨hD'open, hy1.2.1.mono Set.inter_subset_left, fun u hu => hy1.2.2 u hu.1⟩
      ⟨hD'open, hy2.2.1.mono Set.inter_subset_left, fun u hu => hy2.2.2 u hu.1⟩ hy1Nz hWNz
  -- Compute the numerical invariant on the Einstein germ in normal coordinates.
  obtain ⟨κ', hFin, S, hS, hRS, _⟩ := hRay Λ _ hEin
  obtain ⟨_, _, C_aux, _, hObjAux, hRecAux, _, _, _⟩ := hEquiv.1.1 Λ κ' hFin S hS _ hRS
  have hLamPb : ∀ g' : MetricField, CalibratedAffineRecovers Cpb g' →
      normalProlongationLambda g' (fun _ => 1) 0 = Λ := by
    intro g' hRec'
    have hgEq : g' =ᶠ[𝓝 (0 : MPt)] ActualNonlinearMetricPullback.pullback F g₂ :=
      (hProj.2.2.1.2.1 κ Cpb hIncPb hObj₂.2.2.2.1 hLiftPb hMark0Pb).2.1 g' _ hRec' hRecPb
    have hRecAux' : CalibratedAffineRecovers C_aux g' := by
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hgEq.trans hNormalEq, hRecAux.2] with x hx hA; rw [hx]; exact hA
    exact hObjAux.2.2.2.2.2.2.2.2.2.2 g' hRecAux'
  exact ⟨⟨hIncPb, hRul1Pb, hRul2Pb, hObj₂.2.2.2.1, hLiftPb, hObj₂.2.2.2.2.2.1, hObj₂.2.2.2.2.2.2.1,
    hObj₂.2.2.2.2.2.2.2.1, hMark0Pb, hExtPb, hLamPb⟩, hRecPb⟩


/-- Extract the phase, root and sky-frame laws on an original open
parent. The quantitative root bound need only hold on the original
unit bidiscs. -/
private lemma operatorNeighborhood {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    ∃ W ∈ 𝓝 (0 : MPt), Thm912OperatorParentV1 O W := by
  obtain ⟨P, hp, _, hph⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨M, hm, _, _, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, _⟩ :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨D, hd, l, h, _, _, hl, hh, _, _, _, ht⟩ :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨W, sub, ho, hz⟩ := _root_.mem_nhds_iff.mp (inter_mem hp (inter_mem hm hd))
  have hm' : W ⊆ M := fun _ hu => (sub hu).2.1
  exact ⟨W, ho.mem_nhds hz, ho, fun x hx => hph x (sub hx).1,
    fun i x hx => hm2 i x (hm' hx),
    fun i j a b x hx => hm3 i j a b x (hm' hx),
    fun i a b x hx => hm4 i a b x (hm' hx),
    fun i j k a b x hx => hm5 i j k a b x (hm' hx),
    fun i j x σ τ z hx => hm6 i j x σ τ z (hm' hx),
    fun i j => ⟨fun x hx => (hm7 i j).1 x (hm' hx), fun x hx => (hm7 i j).2 x (hm' hx)⟩,
    fun i x hx => hm8 i x (hm' hx), fun i j k x hx => hm9 i j k x (hm' hx),
    l, h, hl, hh, fun i j a b x hx => ht i j a b x (sub hx).2.2⟩

/-- Detect both old rulings by a single affine test with spin one.
Used only for existence near the old mark. -/
private lemma readRulings {ι : Type} {Λ : ℂ} {C : CalibratedAffineTuple ι}
    {x : MPt} {J : Matrix Index Index ℂ}
    (hC : IsCalibratedAffineObject Λ C)
    (hh : ∀ a b z, ∃ k, IsAtlasHolAt C.O C.phi
      (fun p : MPt × (ℂ × ℂ) => C.Q p.1 a b p.2) (x,z) k)
    {F : MPt → MPt} (h0 : F 0 = x) (hd : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap 0)
    (hp : IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C)) :
    Thm912RulingsAtV1 C x J := by
  subst x
  have hk : ∀ a b z i, AtlasInChart C.O (C.Q (F 0) a b z) i → ∀ v : MPt,
      skyKod C.phi C.alpha (fun u => C.Q (F u)) 0 v a b z i =
        skyKod C.phi C.alpha C.Q (F 0) (J.mulVec v) a b z i := by
    intro a b z i hi v
    rw [cal_skyKod_pullback hC.1.1 hd.differentiableAt (hh a b z) hi v, hd.fderiv]
    rfl
  constructor
  · intro b z2
    obtain ⟨pi, hpi, h⟩ := hp.2.1 b z2
    refine ⟨pi, hpi, fun a z1 i hi => ?_⟩
    obtain ⟨lam, hl⟩ := h a z1 i hi
    exact ⟨lam, fun v => (hk a b _ i hi v).symm.trans (hl v)⟩
  · intro a z1
    obtain ⟨lam, hlam, h⟩ := hp.2.2.1 a z1
    refine ⟨lam, hlam, fun b z2 i hi => ?_⟩
    obtain ⟨pi, hp'⟩ := h b z2 i hi
    exact ⟨pi, fun v => (hk a b _ i hi v).symm.trans (hp' v)⟩

private lemma shortNeighborhood
    (hEq : T_5_7_calibrated_affine_equivalence_v1)
    (h83 : T_8_3_general_germ_physical_hom_v1)
    (hRA : T_8_3_ray_affine_pullback_v1)
    {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    ∃ (W : Set MPt) (H : Thm912ShortChartV1 Λ O),
      Thm912OperatorParentV1 O W ∧ H.U ⊆ W ∧ H.phi '' Metric.ball (0 : MPt) H.r ∈ 𝓝 0 := by
  let C := opToCalibratedAffine O
  have hC : IsCalibratedAffineObject Λ C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W, hw, hwOp⟩ := operatorNeighborhood hO
  obtain ⟨g, κ, fin, S, _, _, _, _, _, hrec, _, he, _, hs, hrs, _⟩ := hEq.1.2.1 Λ ι C hC
  obtain ⟨⟨N, r, E, φ, ψ, hn, hr, ha, hφ0, hφD, hb, hψ0, hψD, hψφ, hφψ, hball, _⟩, _⟩ :=
    h83.1 Λ g he
  have hchart : IsCanonicalNormalChartOf Λ g N r E φ ψ :=
    ⟨hn, hr, ha, hφ0, hφD, hb, hψ0, hψD, hψφ, hφψ, hball⟩
  obtain ⟨r₁, _, hr₁, hRay⟩ := hRA.1 Λ κ fin S hs g hrs N r E φ ψ hchart
  obtain ⟨r₂, hr₂, hr₂', hpull, _⟩ :=
    hEq.2.1.2 Λ ι κ fin C S g hC hrec hs hrs N r₁ E φ ψ hRay
  obtain ⟨V, hv, hhol⟩ := hC.1.2.2.1
  obtain ⟨T, ht, hext⟩ := hC.2.2.2.2.2.2.2.2.2.1
  have hall : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W ∧ x ∈ V ∧ x ∈ T ∧
      IsSkyAt C.O C.phi C.alpha C.c C.Q x ∧ Thm912LiftAndPairingAtV1 C g x := by
    filter_upwards [hw, hv, ht, hC.1.2.2.2, hC.2.2.2.2.1, hrec.2] with x hx hxv hxt hxq hxl hxr
    exact ⟨hx, hxv, hxt, hxq, hxl.1, hxl.2.1, hxl.2.2.1, hxl.2.2.2.1, hxl.2.2.2.2, hxr.2.2⟩
  obtain ⟨U, sub, ho, hz⟩ := _root_.mem_nhds_iff.mp hall
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [hφ0] using ha.continuousAt.tendsto
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp (hφ.eventually (ho.mem_nhds hz))
  let r' := min d r₂
  have hp : 0 < r' := lt_min hd hr₂
  have hle : r' ≤ r₂ := min_le_right _ _
  have hle' := hle.trans (hr₂'.trans hr₁)
  have hu : Set.MapsTo φ (Metric.ball (0 : MPt) r') U :=
    fun _ hx => hdU (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hchart' : IsCanonicalNormalChartOf Λ g N r' E φ ψ :=
    ⟨⟨hp, hn.2.1, fun x hx => hn.2.2 x (Metric.ball_subset_ball hle' hx)⟩,
      ⟨hr.1, fun x hx => hr.2 x (Metric.ball_subset_ball hle' hx)⟩,
      ha, hφ0, hφD, hb, hψ0, hψD, hψφ, hφψ,
      fun x hx => hball x (Metric.ball_subset_ball hle' hx)⟩
  have hru : ∀ x ∈ Metric.ball (0 : MPt) r',
      Thm912RulingsAtV1 C (φ x) (jacobian φ x * E x) := by
    intro x hx
    let J := jacobian φ x * E x
    let L := (Matrix.toLin' J).toContinuousLinearMap
    let F : MPt → MPt := fun u => φ x + L u
    have hf : AnalyticAt ℂ F 0 := analyticAt_const.add (L.analyticAt _)
    have hf0 : F 0 = φ x := by simp [F]
    have hfd : HasFDerivAt F L 0 := L.hasFDerivAt.const_add _
    have hb' : ψ (F 0) = x := by
      rw [hf0]
      exact (hball x (Metric.ball_subset_ball hle' hx)).2.2.1
    have hP := hpull F 1 hf (by rw [hb']; exact Metric.ball_subset_ball hle hx)
      (by rw [hb', hf0]) (by rw [hb', FullSpinGroup.vectorMatrix_one, mul_one]; exact hfd)
    exact readRulings hC (fun a b z => hhol a b (φ x,z)
      ⟨(sub (hu hx)).2.1, mem_univ _⟩) hf0 hfd hP.1
  let H : Thm912ShortChartV1 Λ O := ⟨g, N, r', E, φ, ψ, hchart', U, ho, hu,
    fun a b p h => hhol a b p ⟨(sub h.1).2.1, h.2⟩,
    fun _ hx => (sub hx).2.2.2.1, fun _ hx => (sub hx).2.2.2.2,
    fun i zc a b γ z e f D G hg u hdu hgu =>
      hext i zc a b γ z e f D G hg u hdu (sub hgu).2.2.1, hru⟩
  refine ⟨W, H, hwOp, fun _ hx => (sub hx).1, ?_⟩
  have hψ : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ0] using hb.continuousAt.tendsto
  filter_upwards [hψ.eventually (Metric.ball_mem_nhds (0 : MPt) hp), hφψ] with x hx heq
  exact ⟨ψ x, hx, heq⟩

theorem S_9_12_original_short_chart_v1_projective_v1_v1
    (hRay : T_4_2_b_ray_object_exists)
    (hEq : T_5_7_calibrated_affine_equivalence_v1)
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (h83 : T_8_3_general_germ_physical_hom_v1)
    (hRA : T_8_3_ray_affine_pullback_v1)
    (hMove : T_9_12_original_moving_parent_v1_projective_v1) :
    T_9_12_original_short_chart_v1_projective_v1 := by
  have hmark : ∀ {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι},
      IsIndependentOperatorObjectV2 Λ O → ∀ H : Thm912ShortChartV1 Λ O,
      j6eCalPullbackAdm Λ (opToCalibratedAffine O) H.g H.hN H.r H.E H.phi H.psi ∧
      ∀ x ∈ H.phi '' Metric.ball (0 : MPt) H.r,
        H.psi x ∈ Metric.ball (0 : MPt) H.r ∧ H.phi (H.psi x) = x := by
    intro ι Λ O hO H
    refine ⟨onOriginalChart hRay hEq hProj hO.2.2.2.2.2.2.2.2.2.2.2.2.1 H.normal
      H.isOpen H.covers H.hol H.sky H.lift H.ext H.rulings, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [(H.normal.2.2.2.2.2.2.2.2.2.2 b hb).2.2.1]
    exact ⟨hb, rfl⟩
  refine ⟨fun hO => ⟨shortNeighborhood hEq h83 hRA hO, hmark hO⟩, ?_⟩
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites B p x hs Q Λ W hW hx H hpos
  have hQ := B.base.fibre p (B.base.pointParent_subset (B.base.pointCore_subset hs)).1
  obtain ⟨hc, hi⟩ := hmark hQ H
  let M : Thm912OriginalMarkV1 Λ Q x :=
    ⟨H.g, H.hN, H.r, H.E, H.phi, H.psi, hc, (hi x hpos).1, (hi x hpos).2⟩
  exact ⟨M, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hMove B p x hs W hW hx M⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
