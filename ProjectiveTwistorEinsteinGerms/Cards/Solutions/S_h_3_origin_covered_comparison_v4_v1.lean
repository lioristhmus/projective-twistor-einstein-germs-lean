module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_covered_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_quantized_roundtrip_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_quantized_sky_cover_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_root_gluing_v4

import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem refinement_near_zero {ι κ : Type} [Fintype κ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {ref : κ → ι}
    (h : IsOpFiniteRefinementV2 O1 O2 ref) : h4IsOpRefinementNear O1 O2 ref 0 := by
  obtain ⟨_,_,_,_,hSky,hPhase,_,_,_,_,_,hMod,_⟩ := h
  filter_upwards [hSky,hPhase,hMod] with x hS hP hM
  exact ⟨hS,hP,hM⟩

private theorem guarded_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {U : ι → Set P9Pt}
    (h : OpIsLocallyStandardModuleAtV2 O x)
    (hU : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ U i) :
    h4c2c_chartsCoverSky O x id U := by
  intro a b z
  obtain ⟨i,ha,hb,hi⟩ := h.2.2.2.1 a b z
  exact ⟨i,ha,hb,hi,hU _ _ _ _ hi⟩

private theorem module_at_of_sky_data {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (h : H3OriginLocalV4 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  obtain ⟨W,hW,_,_,hd⟩ := h
  exact (hd x (mem_of_mem_nhds hW)).2.2 rfl

private theorem rooted_quantized_arrow
    (hRooted : T_h_3_origin_root_gluing_v4)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {T : ι → ι → κ → κ → F1ZSym} {A : FullSpinGroup.Spin}
    (hO1 : H3OriginAlgebraV4 Lam O1) (hO2 : H3OriginAlgebraV4 Lam O2)
    (hQ : h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k)
    (hT : h4c2cHasOperatorOverlapUnits O1 O2 h k T)
    (hLoc1 : H3OriginLocalV4 O1 0)
    (hLoc2 : H3OriginLocalV4 O2 (h.base 0))
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ O1.modDom 0 i))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0)
      (fun _ j q => ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 j))
    (hStdS : h4RootSliceStandardAtV1 Cs) (hStdT : h4RootSliceStandardAtV1 Ct)
    (hmS : Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0)
    (hmT : Ct.flat (h.base 0) ((false,false),false) f1CalibratedConePt = O2.coneFrame (h.base 0))
    (h0 : h.base 0 = 0) :
    h4HasSliceGluedModuleMapsV1 O1 O2 h k T Cs Ct := by
  obtain ⟨hPhysical,hSrc,hTgt,_,_,hk⟩ := hQ
  have ⟨hAn,_,_,_,_,_,_,_,_,_,_,_,_,hGraph⟩ := hPhysical
  refine hRooted O1 O2 h A k hO1 hO2 hPhysical hk hAn.continuousAt hGraph hLoc1 hLoc2
    (guarded_cover (module_at_of_sky_data hLoc1) hSrc)
    (guarded_cover (module_at_of_sky_data hLoc2) hTgt)
    T hT.1 Cs Ct hStdS hStdT ?_ ?_ hmS hmT
  · intro i j q hq
    simpa using hq.1.1
  · intro i j q hq
    simpa [h0] using hq.1.1

private theorem fine_slice_standard {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) rt)
    (old : β → α) (hx : ∀ a, 0 ∈ Cs.X (old a))
    (hV : ∀ a, N.V a ⊆ Cs.V (old a))
    (hStdE : ∀ a x, N.standard a x = Cs.standard (old a) 0)
    (hS : h4RootSliceStandardAtV1 Cs) :
    h4RootSliceStandardAtV1 N := by
  intro a _ W hW hWV
  rw [hStdE a 0]
  exact hS (old a) (hx a) W hW (hWV.trans (hV a))

private theorem transport_slice_mark {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop} {x : MPt} (hx : x = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) retained)
    (hs : h4RootSliceStandardAtV1 N)
    (hm : N.flat 0 ((false,false),false) f1CalibratedConePt = O.coneFrame 0) :
    let A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained := hx.symm ▸ N
    h4RootSliceStandardAtV1 A ∧
      A.flat x ((false,false),false) f1CalibratedConePt = O.coneFrame x := by
  subst x
  exact ⟨hs,hm⟩

private lemma fixed_affine_from_physical_same_base {ι κ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffinePhysicalArrow C D rho E phi psi h 1)
    (h0 : h.base 0 = 0) (hd : HasFDerivAt h.base (ContinuousLinearMap.id ℂ MPt) 0) :
    IsCalibratedAffineComparison C D h := by
  obtain ⟨ha,_,_,_,hS,hT,hRest⟩ := hh
  rw [h0] at hT
  exact ⟨ha,h0,hd,hS,hT,hRest⟩

theorem S_h_3_origin_covered_comparison_v4_v1
    (hRound : T_h_3_origin_quantized_roundtrip_v4)
    (hSlice : T_h_1_refined_slit_root_slice_v1)
    (hLocal : T_h_3_origin_quantized_sky_cover_v4)
    (hRooted : T_h_3_origin_root_gluing_v4) :
    T_h_3_origin_covered_comparison_v4 := by
  classical
  intro Lam ι κ α β _ _ O1 O2 rho E phi psi h g hO1 hO2 hrho hpsi hphi hE hdphi
    C D hAff gAff hInv gInv rs rt Cs Ct hStd1 hStd2 hRet1 hRet2 hMark1 hMark2
  obtain ⟨m,n,ref1,ref2,U1,U2,R1,R2,hTo,hFrom,kTo,kFrom,TTo,TFrom,
    hR1,hR2,hQTo,hQFrom,hTTo,hTFrom,hBTo,hBFrom,hGTo,hGFrom,hCompS,hCompT⟩ :=
      hRound Lam ι κ O1 O2 rho E phi psi h g hO1 hO2 hrho hpsi hphi hE hdphi hAff gAff hInv gInv
  have hTo0 : hTo.base 0 = 0 := (congrFun hBTo 0).trans hAff.2.1
  have hFrom0 : hFrom.base 0 = 0 := (congrFun hBFrom 0).trans gAff.2.1
  have hR1near := refinement_near_zero hR1
  have hR2near := refinement_near_zero hR2
  have hLoc1 := hLocal.1 O1 hO1
  have hLoc2 := hLocal.1 O2 hO2
  have hLoc1' := hLocal.1 R1.object R1.independent
  have hLoc2' := hLocal.1 R2.object R2.independent
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal1,_,_⟩ := hO1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal2,_,_⟩ := hO2
  have hAt1 := hCal1.1.1
  have hAt2 := hCal2.1.1
  let keep1 a (q : H3ModQ) := ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
  let keep2 a (q : H3ModQ) := ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
  have hCover1 : ∀ a q, keep1 a q → ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a ∧ rs 0 (ref1 a) q := by
    intro a q hq
    have hr := hR1near.self_of_nhds.2.2.1 a hq
    have he : (![q 0,q 1] : H3ModQ) = q := by
      funext b
      fin_cases b <;> rfl
    exact ⟨hq,he ▸ hRet1 (ref1 a) (q 0,q 1) hr⟩
  have hCover2 : ∀ a q, keep2 a q → ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a ∧ rt 0 (ref2 a) q := by
    intro a q hq
    have hr := hR2near.self_of_nhds.2.2.1 a hq
    have he : (![q 0,q 1] : H3ModQ) = q := by
      funext b
      fin_cases b <;> rfl
    exact ⟨hq,he ▸ hRet2 (ref2 a) (q 0,q 1) hr⟩
  have hU1 (a : Fin m) : IsOpen (R1.object.UOp a) ∧ f1IsConic (R1.object.UOp a) :=
    R1.independent.1.1 a
  have hU2 (a : Fin n) : IsOpen (R2.object.UOp a) ∧ f1IsConic (R2.object.UOp a) :=
    R2.independent.1.1 a
  obtain ⟨α',fa,N1,old1,hi1,hx1,hV1,_,hStdE1,hFlat1,hLine1,_,_,_,hF1,_⟩ :=
    hSlice (E := MPt) (fun _ => O1) (fun _ => (0 : MPt)) Cs 0 R1.object ref1 keep1 hAt1 hR1 hR1near
      (module_at_of_sky_data hLoc1) (module_at_of_sky_data hLoc1') hU1 hCover1
  let _ : Fintype α' := fa
  obtain ⟨β',fb,N2,old2,hi2,hx2,hV2,_,hStdE2,hFlat2,hLine2,_,_,_,hF2,_⟩ :=
    hSlice (E := MPt) (fun _ => O2) (fun _ => (0 : MPt)) Ct 0 R2.object ref2 keep2 hAt2 hR2 hR2near
      (module_at_of_sky_data hLoc2) (module_at_of_sky_data hLoc2') hU2 hCover2
  let _ : Fintype β' := fb
  have hStdN1 := fine_slice_standard Cs N1 old1 hx1 (fun a => by rw [hV1 a]; exact Set.inter_subset_left) hStdE1 hStd1
  have hStdN2 := fine_slice_standard Ct N2 old2 hx2 (fun a => by rw [hV2 a]; exact Set.inter_subset_left) hStdE2 hStd2
  have hFrame1 : R1.object.coneFrame 0 = O1.coneFrame 0 := hF1
  have hFrame2 : R2.object.coneFrame 0 = O2.coneFrame 0 := hF2
  have hMarkN1 : N1.flat 0 ((false,false),false) f1CalibratedConePt = R1.object.coneFrame 0 := by
    rw [hFlat1, hMark1, hFrame1]
  have hMarkN2 : N2.flat 0 ((false,false),false) f1CalibratedConePt = R2.object.coneFrame 0 := by
    rw [hFlat2, hMark2, hFrame2]
  let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0)
      (fun _ => keep2) := hTo0.symm ▸ N2
  let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0)
      (fun _ => keep1) := hFrom0.symm ▸ N1
  obtain ⟨hToStandard,hToMark⟩ := transport_slice_mark hTo0 N2 hStdN2 hMarkN2
  obtain ⟨hFromStandard,hFromMark⟩ := transport_slice_mark hFrom0 N1 hStdN1 hMarkN1
  have hMTo := rooted_quantized_arrow hRooted R1.independent R2.independent hQTo hTTo
    hLoc1' (hTo0.symm ▸ hLoc2') N1 Cto hStdN1 hToStandard hMarkN1 hToMark hTo0
  have hMFrom := rooted_quantized_arrow hRooted R2.independent R1.independent hQFrom hTFrom
    hLoc2' (hFrom0.symm ▸ hLoc1') N2 Cfrom hStdN2 hFromStandard hMarkN2 hFromMark hFrom0
  have hDTo : HasFDerivAt hTo.base (ContinuousLinearMap.id ℂ MPt) 0 := by
    rw [hBTo]
    exact hAff.2.2.1
  have hDFrom : HasFDerivAt hFrom.base (ContinuousLinearMap.id ℂ MPt) 0 := by
    rw [hBFrom]
    exact gAff.2.2.1
  have hAfto := fixed_affine_from_physical_same_base hQTo.1 hTo0 hDTo
  have hAffrom := fixed_affine_from_physical_same_base hQFrom.1 hFrom0 hDFrom
  exact ⟨m,n,ref1,ref2,U1,U2,R1,R2,hTo,hFrom,kTo,kFrom,TTo,TFrom,
    hR1,hR2,hQTo,hQFrom,hTTo,hTFrom,hBTo,hBFrom,hGTo,hGFrom,hCompS,hCompT,
    hTo0,hFrom0,α',β',fa,fb,N1,N2,old1,old2,hi1,hi2,hLine1,hLine2,hFlat1,hFlat2,
    hStdN1,hStdN2,hAfto,hAffrom,hMTo,hMFrom⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
