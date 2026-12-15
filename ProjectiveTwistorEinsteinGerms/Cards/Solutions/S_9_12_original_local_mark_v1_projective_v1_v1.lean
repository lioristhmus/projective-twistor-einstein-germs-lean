module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_local_mark_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_analytic_cone_flat_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
Pull back the original incidence and its calibrated lift at the specified
point. Use the normalized Jacobian to get nondegeneracy near the new mark,
then apply Ricci naturality directly on the original point parent.
Reindex the operator data and identify all slit readings on that fibre.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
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


/-- Local pullback using the original laws around the image of the mark. -/
private lemma atOriginalPoint
    (hRay : T_4_2_b_ray_object_exists)
    (hEquiv : T_5_7_calibrated_affine_equivalence_v1)
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    {κ : Type} {Λ : ℂ} {C₂ : CalibratedAffineTuple κ}
    {g₂ : MetricField} {W : Set MPt} {F : MPt → MPt}
    (hObj₂ : IsCalibratedAffineObject Λ C₂)
    (ho : IsOpen W) (hF0 : F 0 ∈ W)
    (hHol2 : ∀ a b, IsAtlasHolOn C₂.O C₂.phi (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => C₂.Q p.1 a b p.2))
    (hSky : ∀ x ∈ W, IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x)
    (hLift : ∀ x ∈ W, Thm912LiftAndPairingAtV1 C₂ g₂ x)
    (hExt2 : h1ProjectiveExtensionOn C₂ W)
    (hg : ∀ y ∈ W, ∀ i j, AnalyticAt ℂ (fun z => g₂ z i j) y)
    (hsym : ∀ y ∈ W, ∀ i j, g₂ y i j = g₂ y j i)
    (hRic : ∀ y ∈ W, ∀ i j,
      WaveMetricGeometry.ricci g₂ (ordinaryMetricInverse g₂) y i j = Λ * g₂ y i j)
    (hFAn : AnalyticAt ℂ F 0)
    (hPb0 : pullback F g₂ 0 = FixedTangent.metric)
    (hr : Thm912RulingsAtV1 C₂ (F 0) (jacobian F 0)) :
    IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C₂) ∧
    CalibratedAffineRecovers (calibratedAffineBasePullback F C₂) (pullback F g₂) ∧
    IsMarkedEinsteinGerm Λ (pullback F g₂) := by
  have hF0Sky : ∀ᶠ x in 𝓝 (F 0), IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hSky x hx)
  have hF0Lift : ∀ᶠ x in 𝓝 (F 0), Thm912LiftAndPairingAtV1 C₂ g₂ x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hLift x hx)
  have hs : ∀ᶠ y in 𝓝 (F 0), ∀ i j, g₂ y i j = g₂ y j i :=
    eventually_of_mem (ho.mem_nhds hF0) fun y hy => hsym y hy
  have hc := ActualDoubleCovariantNaturality.coordinate_hypotheses F g₂ 0 hFAn
    (hg _ hF0) hs (by rw [hPb0]; exact ra_det_metric)
  have hEin : IsMarkedEinsteinGerm Λ (pullback F g₂) := by
    refine ⟨ActualNonlinearMetricPullback.pullback_analytic F hFAn g₂ (F 0) rfl
      (hg _ hF0), ActualNonlinearMetricPullback.pullback_symmetric_germ F hFAn g₂ (F 0) rfl
      hs, hPb0, ?_⟩
    filter_upwards [hc, hFAn.continuousAt.tendsto.eventually (ho.mem_nhds hF0)] with u hu hFu
    exact ActualRicciCoordinateNaturality.einstein_pullback F g₂ u hu.1 hu.2.1 hu.2.2.1
      hu.2.2.2 Λ (hRic _ hFu)
  have hdet : ∀ᶠ u in 𝓝 (0 : MPt), (pullback F g₂ u).det ≠ 0 :=
    hc.mono fun _ hu => hu.2.2.2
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
    refine ⟨hEin.1, ?_⟩
    filter_upwards [hEin.2.1, hdet, hT_F.eventually hF0Lift, hFAn.eventually_analyticAt,
      hT_F.eventually (ho.mem_nhds hF0)] with x hsymx hd hLx hxAn hxHol
    refine ⟨hsymx, hd, fun ab1 ab2 z i hi v w hker u => ?_⟩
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

  -- The frame used for both rulings is the derivative of this same map.
  have hKod : ∀ a b z i, AtlasInChart Cpb.O (Cpb.Q 0 a b z) i →
      ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v a b z i =
        skyKod C₂.phi C₂.alpha C₂.Q (F 0) ((jacobian F 0).mulVec v) a b z i := by
    intro a b z i hi v
    have hJv : (jacobian F 0).mulVec v = fderiv ℂ F 0 v := LinearMap.toMatrix'_mulVec _ _
    dsimp only [Cpb, calibratedAffineBasePullback]
    rw [cal_skyKod_pullback hObj₂.1.1 hFAn.differentiableAt
      (hHol2 a b (F 0,z) ⟨hF0, mem_univ _⟩) hi v, hJv]
  have hRul1Pb : ∀ (b : Bool) (z2 : ℂ), ∃ pi : Fin 2 → ℂ, pi ≠ 0 ∧
      ∀ (ab1 : Bool) (z1 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ lam : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro b z2
    obtain ⟨pi, hnz, hh⟩ := hr.1 b z2
    refine ⟨pi, hnz, ?_⟩
    intro a z1 i hi
    obtain ⟨lam, hl⟩ := hh a z1 i hi
    exact ⟨lam, fun v => (hKod a b _ i hi v).trans (hl v)⟩
  have hRul2Pb : ∀ (ab1 : Bool) (z1 : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
      ∀ (b : Bool) (z2 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ pi : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro ab1 z1
    obtain ⟨lam, hnz, hh⟩ := hr.2 ab1 z1
    refine ⟨lam, hnz, ?_⟩
    intro b z2 i hi
    obtain ⟨pi, hp⟩ := hh b z2 i hi
    exact ⟨pi, fun v => (hKod ab1 b _ i hi v).trans (hp v)⟩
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
  -- Uniqueness of the recovered germ identifies the numerical label.
  obtain ⟨κ', hFin, S, hS, hRS, _⟩ := hRay Λ _ hEin
  obtain ⟨_, _, C_aux, _, hObjAux, hRecAux, _, _, _⟩ := hEquiv.1.1 Λ κ' hFin S hS _ hRS
  have hLamPb : ∀ g' : MetricField, CalibratedAffineRecovers Cpb g' →
      normalProlongationLambda g' (fun _ => 1) 0 = Λ := by
    intro g' hRec'
    have hgEq : g' =ᶠ[𝓝 (0 : MPt)] ActualNonlinearMetricPullback.pullback F g₂ :=
      (hProj.2.2.1.2.1 κ Cpb hIncPb hObj₂.2.2.2.1 hLiftPb hMark0Pb).2.1 g' _ hRec' hRecPb
    have hRecAux' : CalibratedAffineRecovers C_aux g' := by
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hgEq, hRecAux.2] with x hx hA; rw [hx]; exact hA
    exact hObjAux.2.2.2.2.2.2.2.2.2.2 g' hRecAux'
  exact ⟨⟨hIncPb, hRul1Pb, hRul2Pb, hObj₂.2.2.2.1, hLiftPb, hObj₂.2.2.2.2.2.1, hObj₂.2.2.2.2.2.2.1,
    hObj₂.2.2.2.2.2.2.2.1, hMark0Pb, hExtPb, hLamPb⟩, hRecPb, hEin⟩

private lemma h1_reindex_op_admitted {Lam : ℂ} {ι : Type}
    {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hFan : AnalyticAt ℂ F 0)
    (hCal : IsCalibratedAffineObject Lam (calibratedAffineBasePullback F (opToCalibratedAffine O)))
    {Wph Wmod Wmar : Set MPt}
    (hWph : IsOpen Wph ∧ F 0 ∈ Wph ∧ ∀ x ∈ Wph, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k → AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l))
    (hWmod : IsOpen Wmod ∧ F 0 ∈ Wmod ∧
      (∀ x ∈ Wmod, OpIsLocallyStandardModuleAtV2 O x) ∧
      (∀ i, ∀ x ∈ Wmod, ∀ pt ∈ O.modDom x i,
        AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
        O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
        (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
        O.totalCanonCocycle i j x ab1 ab2 p =
          O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
        O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
      (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
        O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
        O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
          O.rootSquareId i k x ab1 ab2 p) ∧
      (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ Wmod →
        (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
        AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
        O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
        O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
      (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) Wmod ∧
        ∀ x ∈ Wmod, O.baseCanonFactor i j x ≠ 0) ∧
      (∀ i, ∀ x ∈ Wmod, O.baseCanonFactor i i x = 1) ∧
      (∀ i j k, ∀ x ∈ Wmod,
        O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
      (∀ x ∈ Wmod, f1IsConeLocalSystem (O.coneLocSys x)) ∧
      (∀ I J, ∀ q ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
        AnalyticOnNhd ℂ (fun x => O.coneLocSys x I J q) Wmod) ∧
      AnalyticOnNhd ℂ O.coneFrame Wmod ∧
      (∀ x ∈ Wmod, O.coneFrame x ≠ 0) ∧
      (∃ h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        (∀ x ∈ Wmod, f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x)) ∧
        (∀ I, ∀ q ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => h x I q) Wmod) ∧
        ∀ x ∈ Wmod, h x ((false, false), false) f1CalibratedConePt = O.coneFrame x))
    (hWmar : IsOpen Wmar ∧ F 0 ∈ Wmar ∧ ∃ rLo rHi fLo fHi : ℝ,
      0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧
      (∀ x ∈ Wmar, fLo ≤ ‖O.coneFrame x‖ ∧ ‖O.coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmar, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        rLo ≤ ‖O.rootTrans i j x ab1 ab2 p‖ ∧ ‖O.rootTrans i j x ab1 ab2 p‖ ≤ rHi)) :
    IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0 := by
  obtain ⟨Wfan, hWfan_sub, hWfan_o, h0_Wfan⟩ := _root_.mem_nhds_iff.mp hFan.eventually_analyticAt
  have hFcont : ContinuousOn F Wfan := fun x hx => (hWfan_sub hx).continuousAt.continuousWithinAt
  let W1 : Set MPt := Wfan ∩ F ⁻¹' Wph
  have hW1_o : IsOpen W1 := hFcont.isOpen_inter_preimage hWfan_o hWph.1
  have h0_W1 : (0 : MPt) ∈ W1 := ⟨h0_Wfan, hWph.2.1⟩
  let W2 : Set MPt := Wfan ∩ F ⁻¹' Wmod
  have hW2_o : IsOpen W2 := hFcont.isOpen_inter_preimage hWfan_o hWmod.1
  have h0_W2 : (0 : MPt) ∈ W2 := ⟨h0_Wfan, hWmod.2.1⟩
  let W3 : Set MPt := Wfan ∩ F ⁻¹' Wmar
  have hW3_o : IsOpen W3 := hFcont.isOpen_inter_preimage hWfan_o hWmar.1
  have h0_W3 : (0 : MPt) ∈ W3 := ⟨h0_Wfan, hWmar.2.1⟩
  rcases hWmod.2.2 with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13,
    ⟨hCone, hCone1, hCone2, hCone3⟩⟩
  rcases hWmar.2.2 with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
  have hInd : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) := by
    refine ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1,
      ⟨W1, hW1_o.mem_nhds h0_W1, hW1_o, fun x hx => hWph.2.2 (F x) hx.2⟩,
      hO.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.1,
      hCal, ?_, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨W3, hW3_o.mem_nhds h0_W3, rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
        fun x hx => hMf (F x) hx.2, fun i j a b x hx => hMr i j a b (F x) hx.2⟩⟩
    refine ⟨W2, hW2_o.mem_nhds h0_W2, hW2_o,
      fun x hx => hm1 (F x) hx.2,
      fun i x hx pt hpt => by
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        have hPair : AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (x, pt.1) :=
          (hFx.comp analyticAt_fst).prod analyticAt_snd
        exact AnalyticAt.comp (g := fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2)
          (f := fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (hm2 i (F x) hx.2 pt hpt) hPair,
      fun i j a b x hx p h1 h2 => by
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        have h := hm3 i j a b (F x) hx.2 p h1 h2
        have hPair : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) (x, p) :=
          (hFx.comp analyticAt_fst).prod analyticAt_snd
        exact ⟨AnalyticAt.comp (g := fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 a b xp.2)
          (f := fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) h.1 hPair, h.2⟩,
      fun i a b x hx p h1 => hm4 i a b (F x) hx.2 p h1,
      fun i j k a b x hx p h1 h2 h3 => hm5 i j k a b (F x) hx.2 p h1 h2 h3,
      fun i j x σ τ p hx => hm6 i j (F x) σ τ p hx.2,
      fun i j => ⟨fun x hx => ((hm7 i j).1 (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => (hm7 i j).2 (F x) hx.2⟩,
      fun i x hx => hm8 i (F x) hx.2,
      fun i j k x hx => hm9 i j k (F x) hx.2,
      fun x hx => hm10 (F x) hx.2,
      fun I J q hq x hx => (hm11 I J q hq (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => (hm12 (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => hm13 (F x) hx.2,
      ⟨fun x => hCone (F x), fun x hx => hCone1 (F x) hx.2,
        fun I q hq x hx => (hCone2 I q hq (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => hCone3 (F x) hx.2⟩⟩
  rcases hCal.1.2.2.1 with ⟨Whol, hWhol_mem, hWhol⟩
  rcases _root_.mem_nhds_iff.mp hWhol_mem with ⟨W4, hW4_sub, hW4_o, h0_W4⟩
  rcases _root_.mem_nhds_iff.mp hCal.1.2.2.2 with ⟨W5, hW5_sub, hW5_o, h0_W5⟩
  let Wloc : Set MPt := W1 ∩ W2 ∩ W4 ∩ W5
  have hWloc_o : IsOpen Wloc := ((hW1_o.inter hW2_o).inter hW4_o).inter hW5_o
  have h0_Wloc : (0 : MPt) ∈ Wloc := ⟨⟨⟨h0_W1, h0_W2⟩, h0_W4⟩, h0_W5⟩
  refine ⟨hInd, Wloc, hWloc_o.mem_nhds h0_Wloc, hWloc_o,
    fun a b y hy => hWhol a b y ⟨hW4_sub hy.1.1.2, hy.2⟩,
    fun x hx => ⟨hW5_sub hx.2, hWph.2.2 (F x) hx.1.1.1.2, hm1 (F x) hx.1.1.2.2⟩⟩

private def h4eReindex_fiber_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ} :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p ≃ H1SymbolFiber O (f 0) i U W p where
  toFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  invFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl
private def h4eReindex_germ_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {p : (ℂ × ℂ) × ℂ} :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p where
  toFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)) hF⟩
  invFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)).symm hF⟩
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

private abbrev h4eReindex_root {ι α : Type} [Fintype α] {O2 : IndependentOperatorTuple ι} {f : MPt → MPt}
    {keep : MPt → ι → H3ModQ → Prop}
    (C2x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O2) (fun _ => f 0)
      keep) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => h4ReindexPointV1 O2 f) (fun _ => (0 : MPt))
      keep :=
  { index := C2x.index, X := C2x.X, V := C2x.V, open_base := C2x.open_base, open_angle := C2x.open_angle,
    standard := C2x.standard,
    line := fun a =>
      { frame := (C2x.line a).frame
        model := fun s hs p hp => (h4eReindex_germ_equiv (O := O2) (f := f)).trans ((C2x.line a).model s hs p hp)
        model_reads := fun s hs p hp v hv => (C2x.line a).model_reads s hs p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv },
    lift := C2x.lift, cover := C2x.cover, flat := C2x.flat, flat_iso := C2x.flat_iso,
    square := fun a b => C2x.square a b,
    angular := fun a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv =>
      C2x.angular a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv }

private theorem sameRoot {ι α : Type} [Fintype α] {Q : IndependentOperatorTuple ι}
    {F : MPt → MPt} (old : H4OriginalRootAtEndpointV1 (α := α) Q (F 0)) :
    ∃ new : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 Q F) 0,
      Thm912ReindexedRootV1 F old new ∧ (F = id → HEq old new) := by
  by_cases h : F = id
  · subst F
    refine ⟨old, ?_, fun _ => HEq.rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    intros
    rfl
  · let new : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 Q F) 0 :=
      ⟨old.keep, h4eReindex_root (f := F) old.atlas, old.cover, old.standard,
        old.rootAnalytic, old.canonical, old.canonicalBase, old.reference⟩
    refine ⟨new, ?_, fun hf => False.elim (h hf)⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    intros
    rfl

variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (B : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (p : H1PassiveParameterV1 k) (x : MPt)

private theorem admitReindex
    (hCone : T_h_4c2c_retained_analytic_cone_flat_v1)
    (hs : (p,x) ∈ B.base.pointCore)
    {W : Set MPt} (hW : Thm912OperatorParentV1 (O p.1 p.2) W) (hx : x ∈ W)
    (F : MPt → MPt) (hF : AnalyticAt ℂ F 0) (h0 : F 0 = x)
    (hCal : IsCalibratedAffineObject (L p.1 p.2)
      (calibratedAffineBasePullback F (opToCalibratedAffine (O p.1 p.2)))) :
    IsIndependentOperatorObjectV2 (L p.1 p.2) (h4ReindexPointV1 (O p.1 p.2) F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 (O p.1 p.2) F) 0 := by
  let Q := O p.1 p.2
  obtain ⟨hWo, hph, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, rlo, rhi, hr1, hr2, hr⟩ := hW
  obtain ⟨_, _, hlo, _, hb⟩ := B.base.coneVector_margins
  let f := fun s : H1PassivePointV1 k => (O s.1.1 s.1.2).coneFrame s.2
  let S := h4ConeFrameParentV1 B.base.pointParent f
  obtain ⟨ho, hsub, g, hg, _⟩ := hCone.1 B.base.pointParent B.base.pointCore _ f
    B.base.flat_transition_joint B.base.coneVector_joint B.base.pointCore_subset
    (fun s h => norm_pos_iff.mp (hlo.trans_le (hb s h).1))
  let M := W ∩ {u | (p,u) ∈ S}
  have hMo : IsOpen M := hWo.inter (ho.preimage (continuous_const.prodMk continuous_id))
  have hMx : F 0 ∈ M := h0.symm ▸ (show x ∈ M from ⟨hx, hsub hs⟩)
  have hA : ∀ u : MPt, AnalyticAt ℂ (fun v => (p,v)) u :=
    fun _ => analyticAt_const.prod analyticAt_id
  have hc : AnalyticAt ℂ Q.coneFrame x :=
    (B.base.coneVector_joint (p,x) (B.base.pointCore_subset hs)).comp (hA x)
  let l := ‖Q.coneFrame x‖ / 2
  let h := ‖Q.coneFrame x‖ + 1
  have hpos : 0 < ‖Q.coneFrame x‖ := hlo.trans_le (hb _ hs).1
  have hl : l < ‖Q.coneFrame x‖ := half_lt_self hpos
  have hh : ‖Q.coneFrame x‖ < h := lt_add_one _
  let N := interior (W ∩ {u | ‖Q.coneFrame u‖ ∈ Ioo l h})
  have hNx : F 0 ∈ N := by
    rw [h0]
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (hWo.mem_nhds hx)
      (hc.continuousAt.norm.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hl, hh⟩)))
  have hQ := B.base.fibre p (B.base.pointParent_subset (B.base.pointCore_subset hs)).1
  refine h1_reindex_op_admitted (Wph := W) (Wmod := M) (Wmar := N) hQ hF hCal
    ⟨hWo, h0.symm ▸ hx, hph⟩
    ⟨hMo, hMx, fun u hu => B.base.locally_standard (p,u) hu.2.1,
      fun i u hu => hm2 i u hu.1,
      fun i j a b u hu => hm3 i j a b u hu.1,
      fun i a b u hu => hm4 i a b u hu.1,
      fun i j t a b u hu => hm5 i j t a b u hu.1,
      fun i j u σ τ z hu => hm6 i j u σ τ z hu.1,
      fun i j => ⟨fun u hu => (hm7 i j).1 u hu.1, fun u hu => (hm7 i j).2 u hu.1⟩,
      fun i u hu => hm8 i u hu.1, fun i j t u hu => hm9 i j t u hu.1,
      fun u hu => B.base.flat_transition_joint.2.1 (p,u) hu.2.1,
      fun I J q hq u hu => (B.base.flat_transition_joint.2.2 I J q hq (p,u) hu.2.1).comp (hA u),
      fun u hu => (B.base.coneVector_joint (p,u) hu.2.1).comp (hA u),
      fun _ hu => hu.2.2, fun u => g (p,u), fun u hu => hg.1.1 (p,u) hu.2,
      fun I q hq u hu => (hg.1.2 I q hq (p,u) hu.2).comp (hA u), fun u hu => hg.2 (p,u) hu.2⟩
    ⟨isOpen_interior, hNx, rlo, rhi, l, h, hr1, hr2, half_pos hpos, (hl.trans hh).le,
      fun u hu => ⟨(interior_subset hu).2.1.le, (interior_subset hu).2.2.le⟩,
      fun i j a b u hu => hr i j a b u (interior_subset hu).1⟩

private theorem originalLocal
    (hs : (p,x) ∈ B.base.pointCore)
    {W : Set MPt} (hW : Thm912OperatorParentV1 (O p.1 p.2) W) (hx : x ∈ W)
    {P T : MPt → MPt} (hT : ∀ u, AnalyticAt ℂ T u)
    (hTx : T x = 0) (hPT : Function.RightInverse T P)
    (hLoc : h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 (O p.1 p.2) P) 0) :
    h4HasLocalSkyModuleDataV1 (O p.1 p.2) x := by
  obtain ⟨A, hA, ho, hhol, _⟩ := hLoc
  let V := W ∩ {u | (p,u) ∈ B.skyParent} ∩ T ⁻¹' A
  have hVo : IsOpen V := (hW.1.inter (B.skyParent_open.preimage
    (continuous_const.prodMk continuous_id))).inter
      (ho.preimage (continuous_iff_continuousAt.mpr fun y => (hT y).continuousAt))
  have hxV : x ∈ V := ⟨⟨hx, B.skyParent_core hs⟩, by rw [Set.mem_preimage, hTx]; exact mem_of_mem_nhds hA⟩
  refine ⟨V, hVo.mem_nhds hxV, hVo, ?_, fun u hu => ⟨B.sky_at (p,u) hu.1.2,
    hW.2.1 u hu.1.1, B.base.locally_standard (p,u) (B.skyParent_subset hu.1.2).1⟩⟩
  intro a b y hy
  let G := fun z : MPt × (ℂ × ℂ) => (T z.1, z.2)
  have hG : AnalyticAt ℂ G y := ((hT y.1).comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨i, hi, hd⟩ := hhol a b (G y) ⟨hy.1.2, trivial⟩
  have hinv : ∀ u, P (T u) = u := hPT
  refine ⟨i, ?_, ?_⟩
  · simpa only [G, h4ReindexPointV1, Function.comp_apply, hinv] using hG.continuousAt.eventually hi
  · simpa only [G, h4ReindexPointV1, Function.comp_def, hinv] using hd.comp y hG.differentiableAt


theorem S_9_12_original_local_mark_v1_projective_v1_v1
    (hRay : T_4_2_b_ray_object_exists)
    (hEq : T_5_7_calibrated_affine_equivalence_v1)
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hSite : T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1)
    (hCone : T_h_4c2c_retained_analytic_cone_flat_v1) :
    T_9_12_original_local_mark_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites B p x hs Q Λ W hW hx
    Z g ho hxZ hHol hSky hLift hExt hg hsym hRic e J hOrth hRul P T H
  have hQ := B.base.fibre p (B.base.pointParent_subset (B.base.pointCore_subset hs)).1
  have hP0 : P 0 = x := by simp [P, thm912MarkInV1]
  have hTx : T x = 0 := by simp [T, thm912MarkOutV1]
  have hleft : Function.LeftInverse T P := by
    intro z
    simp [T, P, thm912MarkOutV1, thm912MarkInV1]
  have hright : Function.RightInverse T P := by
    intro z
    simp [T, P, thm912MarkOutV1, thm912MarkInV1]
  have hPa : ∀ z, AnalyticAt ℂ P z := fun _ =>
    analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hTa : ∀ z, AnalyticAt ℂ T z := fun z =>
    (e.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hd : ∀ z, HasFDerivAt P (e : MPt →L[ℂ] MPt) z :=
    fun _ => e.toContinuousLinearMap.hasFDerivAt.const_add x
  have hJ : jacobian P 0 = J := by
    unfold jacobian
    rw [(hd 0).fderiv]
  have hpb : pullback P g 0 = FixedTangent.metric := by
    unfold pullback
    rw [hJ, hP0, hOrth]
  obtain ⟨hcal, hrec, hein⟩ := atOriginalPoint hRay hEq hProj
    (F := P) (g₂ := g) (C₂ := opToCalibratedAffine Q)
    hQ.2.2.2.2.2.2.2.2.2.2.2.2.1 ho (by rw [hP0]; exact hxZ)
    hHol hSky hLift hExt hg hsym hRic (hPa 0) hpb (by rw [hJ, hP0]; exact hRul)
  have hp := admitReindex B p x hCone hs hW hx P (hPa 0) hP0 hcal
  have hloc := originalLocal B p x hs hW hx hTa hTx hright hp.2
  have hcanon : h4EndpointCanonicalRootFactorsV1 Q (P 0) := (hSite.1 _ hp.1).self_of_nhds
  rw [hP0] at hcanon
  refine ⟨hQ, hloc, hcanon, hSite.2 B.base (p,x) hs hloc (Or.inl hcanon),
    hP0, hTx, hleft, hright, fun z => ⟨hPa z, hTa z⟩, hd, ?_, hp.1, hp.2, hein, hrec, ?_,
    congrArg Q.Q hP0, congrArg Q.tau hP0, congrArg Q.modDom hP0, congrArg Q.modAct hP0,
    congrArg Q.tauMod hP0, congrArg Q.coneFrame hP0, congrArg Q.skyFrame hP0,
    congrArg Q.coneLocSys hP0, fun old => sameRoot old⟩
  · intro hz he
    constructor
    · funext z
      simp [P, thm912MarkInV1, hz, he]
    · funext z
      simp [T, thm912MarkOutV1, hz, he]
  · exact (hcal.2.2.2.2.1).mono (fun _ hu => hu.2.2.2.1)

end ProjectiveTwistorEinsteinGerms.Cards
end
