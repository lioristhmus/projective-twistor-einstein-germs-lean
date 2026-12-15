module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_point_pullback_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- A coordinate change is made on the point variables on both sides.
-- The chart maps, units and translations remain the given ones.
private theorem h3v5Rebase {ι κ : Type} {C : CalibratedAffineTuple ι}
    {D : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison C D h)
    (f g : MPt → MPt) (hf : f 0 = 0) (hg : g 0 = 0)
    (ht : Tendsto f (𝓝 0) (𝓝 0)) (hfg : ∀ᶠ x in 𝓝 (0 : MPt), h.base (f x) = g x) :
    IsCalibratedAffineComparison (calibratedAffineBasePullback f C)
      (calibratedAffineBasePullback g D) {h with base := id} := by
  obtain ⟨_,_,_,hs,htg,ha,hb,hc,hd,he,hi,hj,hq⟩ := hh
  refine ⟨analyticAt_id,rfl,hasFDerivAt_id (𝕜 := ℂ) (0 : MPt),?_,?_,ha,hb,hc,hd,he,hi,hj,?_⟩
  · change IsAtlasNbhd C.U C.O C.phi h.Vsrc {p | ∃ a b z, p = C.Q (f 0) a b z}
    rwa [hf]
  · change IsAtlasNbhd D.U D.O D.phi h.Vtgt {p | ∃ a b z, p = D.Q (g 0) a b z}
    rwa [hg]
  · filter_upwards [ht.eventually hq,hfg] with x hx heq
    rw [heq] at hx
    exact hx

-- The normal chart can be used at its centre. The derivative of the
-- point comparison is the identity, so the spin element here is one.
private theorem h3v5Cal (normal : T_h_4c2c_moving_recenter_and_spin_core_v1)
    {κ : Type} [Fintype κ] {L : ℂ} {O : IndependentOperatorTuple κ} {F : MPt → MPt}
    (ho : IsIndependentOperatorObjectV2 L O)
    (ha : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0) :
    IsCalibratedAffineObject L (calibratedAffineBasePullback F (opToCalibratedAffine O)) := by
  obtain ⟨g,hN,ρ,E,φ,ψ,_,_,hn,hpull⟩ := (normal.1 O ho).1
  obtain ⟨hr,he,_,hφ,hDφ,_,hψ,_⟩ := hn
  have hj : ActualNonlinearMetricPullback.jacobian φ 0 = 1 := by
    change LinearMap.toMatrix' (fderiv ℂ φ 0).toLinearMap = 1
    rw [hDφ.fderiv]
    exact LinearMap.toMatrix'_id
  have hu : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
    apply ContinuousLinearMap.ext
    exact fun _ => Matrix.one_mulVec _
  refine (hpull F 1 ha ?_ ?_ ?_).1
  · rw [h0,hψ]
    exact Metric.mem_ball_self hr.1
  · rw [h0,hψ,hφ]
  · rw [h0,hψ,hj,he.1,FullSpinGroup.vectorMatrix_one,Matrix.one_mul,Matrix.one_mul,hu]
    exact hd

-- Pull back each of the phase, module and margin windows before
-- restricting the joint holomorphic fields to the new point base.
private theorem h3v5Reindex {L : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    (hO : IsIndependentOperatorObjectV2 L O)
    (hFan : AnalyticAt ℂ F 0) (hF0 : F 0 = 0)
    (hCal : IsCalibratedAffineObject L (calibratedAffineBasePullback F (opToCalibratedAffine O))) :
    IsIndependentOperatorObjectV2 L (h4ReindexPointV1 O F) := by
  obtain ⟨Wp,hpn,hpo,hp⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨Wm,hmn,hmo,hm⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Wr,hrn,rLo,rHi,fLo,fHi,hr1,hr2,hf1,hf2,hMf,hMr⟩ :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [hF0] using hFan.continuousAt.tendsto
  obtain ⟨U,hu,ho,hw⟩ := mem_nhds_iff.mp hFan.eventually_analyticAt
  have hco : ContinuousOn F U := fun _ hx => (hu hx).continuousAt.continuousWithinAt
  obtain ⟨hm1,hm2,hm3,hm4,hm5,hm6,hm7,hm8,hm9,hm10,hm11,hm12,hm13,
    hCone,hCone1,hCone2,hCone3⟩ := hm
  refine ⟨hO.1,hO.2.1,hO.2.2.1,hO.2.2.2.1,hO.2.2.2.2.1,hO.2.2.2.2.2.1,
    hO.2.2.2.2.2.2.1,hO.2.2.2.2.2.2.2.1,
    ⟨U ∩ F ⁻¹' Wp,inter_mem (ho.mem_nhds hw) (ht hpn),hco.isOpen_inter_preimage ho hpo,
      fun x hx => hp (F x) hx.2⟩,
    hO.2.2.2.2.2.2.2.2.2.1,hO.2.2.2.2.2.2.2.2.2.2.1,hO.2.2.2.2.2.2.2.2.2.2.2.1,
    hCal,?_,hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ⟨F ⁻¹' Wr,ht hrn,rLo,rHi,fLo,fHi,hr1,hr2,hf1,hf2,fun x hx => hMf (F x) hx,
      fun i j a b x hx => hMr i j a b (F x) hx⟩⟩
  refine ⟨U ∩ F ⁻¹' Wm,inter_mem (ho.mem_nhds hw) (ht hmn),hco.isOpen_inter_preimage ho hmo,
    fun x hx => hm1 (F x) hx.2,?_,?_,
    fun i a b x hx p h1 => hm4 i a b (F x) hx.2 p h1,
    fun i j k a b x hx p h1 h2 h3 => hm5 i j k a b (F x) hx.2 p h1 h2 h3,
    fun i j x σ τ p hx => hm6 i j (F x) σ τ p hx.2,
    fun i j => ⟨fun x hx => ((hm7 i j).1 (F x) hx.2).comp (hu hx.1),
      fun x hx => (hm7 i j).2 (F x) hx.2⟩,
    fun i x hx => hm8 i (F x) hx.2,
    fun i j k x hx => hm9 i j k (F x) hx.2,
    fun x hx => hm10 (F x) hx.2,
    fun I J q hq x hx => (hm11 I J q hq (F x) hx.2).comp (hu hx.1),
    fun x hx => (hm12 (F x) hx.2).comp (hu hx.1),
    fun x hx => hm13 (F x) hx.2,
    ⟨fun x => hCone (F x),fun x hx => hCone1 (F x) hx.2,
      fun I q hq x hx => (hCone2 I q hq (F x) hx.2).comp (hu hx.1),
      fun x hx => hCone3 (F x) hx.2⟩⟩
  · intro i x hx p hp
    have hFx : AnalyticAt ℂ F x := hu hx.1
    have hPair : AnalyticAt ℂ (fun t : MPt × (ℂ × ℂ) => (F t.1,t.2)) (x,p.1) :=
      (hFx.comp analyticAt_fst).prod analyticAt_snd
    exact (hm2 i (F x) hx.2 p hp).comp
      (f := fun t : MPt × (ℂ × ℂ) => (F t.1,t.2)) (x := (x,p.1))
      hPair
  · intro i j a b x hx p hp hq
    have hFx : AnalyticAt ℂ F x := hu hx.1
    have hPair : AnalyticAt ℂ (fun t : MPt × (ℂ × ℂ) => (F t.1,t.2)) (x,p) :=
      (hFx.comp analyticAt_fst).prod analyticAt_snd
    have hr := hm3 i j a b (F x) hx.2 p hp hq
    exact ⟨hr.1.comp (f := fun t : MPt × (ℂ × ℂ) => (F t.1,t.2)) (x := (x,p))
      hPair,hr.2⟩

theorem S_h_3_relative_point_pullback_v5_v1
    (normal : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (comp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (recog : T_5_7_affine_recognition_v1)
    (equiv : T_5_7_calibrated_affine_equivalence_v1) :
    T_h_3_relative_point_pullback_v5 := by
  intro ι κ _ L O1 O2 h g F C D hC hO hh hg hf hinv Y D' h' g'
  have h0 : F 0 = 0 := hf.self_of_nhds.symm.trans hh.2.1
  have ha : AnalyticAt ℂ F 0 := hh.1.congr hf
  have hd := hh.2.2.1.congr_of_eventuallyEq hf.symm
  have hD : IsCalibratedAffineObject L D' := h3v5Cal normal hO ha h0 hd
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h0] using ha.continuousAt.tendsto
  have h'c : IsCalibratedAffineComparison C D' h' :=
    h3v5Rebase hh id F rfl h0 tendsto_id hf
  have g'c : IsCalibratedAffineComparison D' C g' := by
    refine h3v5Rebase hg F id h0 rfl ht ?_
    filter_upwards [hf,hinv] with x hx hi
    rw [← hx]
    exact hi
  have cycle {α β : Type} (A : CalibratedAffineTuple α) (B : CalibratedAffineTuple β)
      (a : CalibratedAffineHom α β) (b : CalibratedAffineHom β α)
      (hA : IsCalibratedAffineObject L A) (hB : IsCalibratedAffineObject L B)
      (ha : IsCalibratedAffineComparison A B a) (hb : IsCalibratedAffineComparison B A b)
      (hid : (b.base ∘ a.base) =ᶠ[𝓝 (0 : MPt)] id) :
      CalibratedAffineComparisonGermEq A A (h4CompAffHom B a b) (idCalibratedAffineHom A) := by
    obtain ⟨w,_,_,_,_,_,_,_,_,hw,_⟩ := equiv.1.2.1 L α A hA
    exact (recog.2.2.1 L α α A A hA hA w w hw hw).2.2 _ _
      (comp L α β α A B A a b hA hB hA ha hb) (recog.2.1.1 L α A hA) hid
  have hs (x : MPt) : h4ReindexPointV1 Y (fun _ => x) =
      h4ReindexPointV1 O2 (fun _ => F x) := rfl
  refine ⟨h3v5Reindex hO ha h0 hD,h'c,g'c,
    cycle C D' h' g' hC hD h'c g'c EventuallyEq.rfl,
    cycle D' C g' h' hD hC g'c h'c EventuallyEq.rfl,?_,hs,?_⟩
  · rw [hs,h0]
  · exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,Iff.rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
