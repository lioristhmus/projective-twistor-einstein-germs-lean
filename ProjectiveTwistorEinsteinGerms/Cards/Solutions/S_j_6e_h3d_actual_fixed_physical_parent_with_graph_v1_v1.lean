module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_actual_fixed_physical_parent_with_graph_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_finite_physical_hom_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_slit_original_frame_physical_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_actual_fixed_ray_retained_physical_local_map_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private lemma c6bAngle_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phiOldSeed : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phiOldSeed)
    {p q : ι × P9Pt} (h : AtlasSame O phiOldSeed p q) : AtlasSame O phiOldSeed q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma c6bAngle_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phiOldSeed : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phiOldSeed)
    {p q r : ι × P9Pt} (h₁ : AtlasSame O phiOldSeed p q) (h₂ : AtlasSame O phiOldSeed q r) :
    AtlasSame O phiOldSeed p r := by
  have h := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨h.1, by rw [← h.2, h₁.2, h₂.2]⟩

/-- The physical parent already owns this angle. Its own graph and any
other supplied original graph into the same target read agree in that
one original source patch. No rooting or new chart selection is needed. -/
private theorem dot2025FixedPhysicalParentAngleOnSameGraph
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (phiOldSeed psiOldSeed : Point → Point)
    (spin : FullSpinGroup.Spin)
    (hAtS : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAtT : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSky : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hPhys : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1)
      (opToCalibratedAffine O2) ρ E phiOldSeed psiOldSeed h spin)
    (qt qs : H3ModQ)
    (hqt : qt ∈ Metric.ball ![P.center.1,P.center.2] P.radius)
    (hMaps : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch P.i).1 (O1.modPatch P.i).2 (qs 0,qs 1))
      (O2.Q (h.base 0) (O2.modPatch P.j).1 (O2.modPatch P.j).2 (qt 0,qt 1))) :
    qs = P.angle qt := by
  have hParent := (P.spec.2.2.2.2.2.2.2.1 qt hqt).2.2
  obtain ⟨u,hQu,hu,hSu⟩ := hPhys.2.2.2.2.2.2.2.2.1 _ _ hMaps
  obtain ⟨v,hQv,hv,hSv⟩ := hPhys.2.2.2.2.2.2.2.2.1 _ _ hParent
  have huv := c6bAngle_trans hAtT (c6bAngle_symm hAtT hQu) hQv
  have hInv := hPhys.2.2.2.2.2.2.2.1.1 u v hu hv huv
  have hOld := c6bAngle_trans hAtS (c6bAngle_symm hAtS hSu) (c6bAngle_trans hAtS hInv hSv)
  have hAngles := hSky.2.1.1 _ _ _ _ _ _ hOld
  have h0 : qs 0 = P.angle qt 0 :=
    hAngles.1.elim And.right (fun w => (w.1 rfl).elim)
  have h1 : qs 1 = P.angle qt 1 :=
    hAngles.2.elim And.right (fun w => (w.1 rfl).elim)
  funext n
  fin_cases n
  · exact h0
  · exact h1

/-- Apply the same-graph read before making the centered rooted window. -/
private theorem dot2025FixedPhysicalParentCenterAngle
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (phiOldSeed psiOldSeed : Point → Point)
    (spin : FullSpinGroup.Spin)
    (hAtS : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAtT : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSky : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hPhys : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1)
      (opToCalibratedAffine O2) ρ E phiOldSeed psiOldSeed h spin)
    (i : ι) (j : κ) (qB qS : ℂ × ℂ)
    (hi : P.i = i) (hj : P.j = j) (hcenter : P.center = qB)
    (hMaps : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qS)
      (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 qB)) :
    P.angle ![qB.1,qB.2] = ![qS.1,qS.2] := by
  have hHit : (![qB.1,qB.2] : H3ModQ) ∈ Metric.ball ![P.center.1,P.center.2] P.radius := by
    rw [hcenter]
    exact Metric.mem_ball_self P.spec.1
  symm
  exact dot2025FixedPhysicalParentAngleOnSameGraph P ρ E phiOldSeed psiOldSeed spin hAtS hAtT hSky hPhys
    ![qB.1,qB.2] ![qS.1,qS.2] hHit
    (by simpa only [hi,hj,Matrix.cons_val_zero,Matrix.cons_val_one,Prod.eta] using hMaps)

private theorem chartsCoverSky_in_chart {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {G : ι → Set P9Pt} (hG : ∀ i, G i ⊆ O.UY i)
    (hCov : h4c2c_chartsCoverSky O x id G) :
    h4c2c_chartsCoverSky O x id (fun i => O.UY i ∩ G i) := by
  intro a b z
  obtain ⟨i, hn1, hn2, hIn, hMem⟩ := hCov a b z
  exact ⟨i, hn1, hn2, hIn, hG i hMem, hMem⟩

private theorem source_slice {ι : Type} {O : IndependentOperatorTuple ι}
    {W : Set MPt} {x : MPt} (hx : x ∈ W)
    (hHol : ∀ a b, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => O.Q p.1 a b p.2)) :
    ∀ a b, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x a b z) := by
  intro a b z _
  obtain ⟨j, hin, hd⟩ := hHol a b (x, z) ⟨hx, trivial⟩
  have hComp : ContinuousAt (fun w : ℂ × ℂ => (x, w)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact ⟨j, hComp.eventually hin, hd.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩

/-- The physical parent at the actual specified old pair and target ray.
No finite physical-parent subcover or arrows on overlaps are produced. -/
theorem S_j_6e_h3d_actual_fixed_physical_parent_with_graph_v1_v1
    (hMoveCover : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hRecenter : T_h_4c2b_recenter_retained_source_v1)
    (hSlit : T_h_4c2b_slit_original_frame_physical_v1)
    (hRetainedLocalMap : T_j_6e_h3d_actual_fixed_ray_retained_physical_local_map_v1) : T_j_6e_h3d_actual_fixed_physical_parent_with_graph_v1 := by
  intro Lam ι κ O1 O2 rho E phi psi h A k hO1 hO2 hPhys hk hBase0 hGraph
    hLoc1 hLoc2 hGuard1 hGuard2 i j q hHit
  have ⟨_, _, _, _, hVs, hVt, hf, hfInv, hFwd, hBwd, hDiff, hContact, _, _⟩ := hPhys
  have ⟨hZ1, _, _, hDarb1, hPhase1, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  have ⟨hZ2, _, _, hDarb2, hPhase2, _, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨Wc,hWc,_,hCovered⟩ :=
    hMoveCover.2 0 id id O1.UY O2.UY k hO1 hO2
      hPhys hBase0 hGraph hLoc1 hLoc2 hCal1.1.1.1 hCal2.1.1.1
      (chartsCoverSky_in_chart (fun a => (hVs.1 a).2) hGuard1)
      (chartsCoverSky_in_chart (fun b => (hVt.1 b).2) hGuard2)
      (fun a b V U hV hcV hVs' hU hcU hU' hMap =>
        hk a b V U hV hcV hVs' hU hcU (fun _ hy => (hU' hy).1) hMap)
  obtain ⟨hStd1,hStd2,hCovZero⟩ := hCovered 0 (mem_of_mem_nhds hWc)
  obtain ⟨Ws, hWs, _, hHol1, hData1⟩ := hLoc1
  obtain ⟨Wt, hWt, _, _, hData2⟩ := hLoc2
  have h0 := mem_of_mem_nhds hWs
  have hx := mem_of_mem_nhds hWt
  let R := h4RecenterPointV1 O1 0
  let g := h4RecenterArrowSourceV1 h 0
  obtain ⟨hStdR,hSkyR,hQ,hMod,hAct,_,_,_,_,hBase,hDom⟩ := hRecenter O1 O2 h 0
  change R.Q 0 = O1.Q 0 at hQ
  change R.modDom 0 = O1.modDom 0 at hMod
  change R.modAct 0 = O1.modAct 0 at hAct
  change g.base 0 = h.base 0 at hBase
  change ∀ i j, opCompPhaseMap R g i j = opCompPhaseMap O1 h i j ∧
    opCompDtgt R O2 g i j = opCompDtgt O1 O2 h i j ∧
    opCompModDsrcV2 R O2 g i j = h4ModSrcAtV1 O1 O2 h 0 i j ∧
    opCompModDtgtV2 R O2 g i j = h4ModTgtAtV1 O1 O2 h 0 i j at hDom
  have hCov : ∀ a b (z : ℂ × ℂ), ∃ i j q,
      P1P1Same a b z (O2.modPatch j).1 (O2.modPatch j).2 q ∧
      (q, (1 : ℂ)) ∈ opCompModDtgtV2 R O2 g i j := by
    intro a b z
    obtain ⟨ii,jj,_,q',hSame,_,_,_,_,_,_,_,_,_,_,_,_,hRad⟩ := hCovZero a b z
    have hHit' := (hRad 1 one_ne_zero).2.2.2
    exact ⟨ii,jj,q',hSame,by rwa [(hDom ii jj).2.2.2]⟩
  have hHolR : ∀ a b, IsAtlasHolOn R.OY R.phiY Set.univ (fun z : ℂ × ℂ => R.Q 0 a b z) := by
    rw [hQ]
    exact source_slice h0 hHol1
  have hStdT : OpIsLocallyStandardModuleAtV2 O2 (g.base 0) := by rwa [hBase]
  have hSkyT : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (g.base 0) := by
    rw [hBase]
    exact (hData2 (h.base 0) hx).1
  have hkR (i : ι) (j : κ) :
      f1IsSheafLocalOpMap (R.UOp i) (opCompDtgt R O2 g i j) (k i j) (opCompPhaseMap R g i j) := by
    rw [(hDom i j).1, (hDom i j).2.1]
    exact hk i j
  have hgHit : (q,(1 : ℂ)) ∈ opCompModDtgtV2 R O2 g i j := by rwa [(hDom i j).2.2.2]
  obtain ⟨q0,hdsrc0,hmaps0⟩ := hgHit.2
  have hData := hRetainedLocalMap (O1 := R) (O2 := O2) (h := g) (kOp := k)
    hCal1.1.1 hCal2.1.1 (hSkyR.mpr (hData1 0 h0).1) hSkyT hHolR
    hDarb1 hDarb2 (fun a => ⟨(hZ1.1 a).1,(hZ1.1 a).2,hPhase1 a⟩)
    (fun a => ⟨(hZ2.1 a).1,(hZ2.1 a).2,hPhase2 a⟩)
    (hStdR.mpr hStd1) hStdT hVs.1 hVt.1 hf hfInv (fun p q => ⟨hFwd p q,hBwd p q⟩)
    (fun a b => (hDiff a b).1) hContact hCov i j (hkR i j) q0 q hgHit hdsrc0 hmaps0
  have hLift (U : Set F1PhasePt) (V : Set ((ℂ × ℂ) × ℂ)) :
      OpModDomLiftsInto R 0 i U V ↔ OpModDomLiftsInto O1 0 i U V := by
    unfold OpModDomLiftsInto
    rw [hQ,hMod]
    rfl
  obtain ⟨r,Vs,F,FI,χ,χI,lam,J,φ1,φ1I,φ2,φ2I,Φ,iso1,iso1I,iso2,iso2I,τ,τI,hPacket⟩ := hData
  obtain ⟨hRad,hOpen,hConn,hDS,hDT,hχAn,hχIAn,hGraphF,hGraphI,_hExactCenter,hTail⟩ := hPacket
  -- Forget only the additional central-angle field in the local packet.
  -- Transport these very same witnesses, not an unrelated existential.
  have hData' : h4RetainedMovingLocalMapV1 O1 O2 h k 0 i j q := by
    unfold h4RetainedMovingLocalMapV1
    refine ⟨r,Vs,F,FI,χ,χI,lam,J,φ1,φ1I,φ2,φ2I,Φ,iso1,iso1I,iso2,iso2I,τ,τI,?_⟩
    have hTransport := And.intro hRad (And.intro hOpen (And.intro hConn (And.intro hDS
      (And.intro hDT (And.intro hχAn (And.intro hχIAn (And.intro hGraphF
        (And.intro hGraphI hTail))))))))
    simp only [hBase,hQ,hAct,hLift,(hDom i j).1,(hDom i j).2.1,(hDom i j).2.2.1,
      (hDom i j).2.2.2] at hTransport
    simpa only [R,g,h4RecenterPointV1,h4ReindexPointV1,h4RecenterArrowSourceV1] using hTransport
  have hMapsOld : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0)
      (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q) := by
    rw [← hQ, ← hBase]
    exact hmaps0
  obtain ⟨r',Vs',F',FI',χ',χI',lam',J',φ1',φ1I',φ2',φ2I',Φ',iso1',iso1I',iso2',iso2I',τ',τI',hAll⟩ :=
    hSlit O1 O2 h k 0 i j q hStd1 hStd2 hData'
  let P : H4FinitePhysicalParentV1 O1 O2 h k :=
    ⟨i,j,q,hHit,r',Vs',F',FI',χ',χI',lam',J',φ1',φ1I',φ2',φ2I',Φ',iso1',iso1I',iso2',iso2I',τ',τI',hAll⟩
  refine ⟨P,rfl,rfl,rfl,?_,?_⟩
  · exact ⟨q0,hMapsOld,dot2025FixedPhysicalParentCenterAngle
      P rho E phi psi A hCal1.1.1 hCal2.1.1 (hData1 0 h0).1 hPhys
      i j q q0 rfl rfl rfl hMapsOld⟩
  · intro qt qs hqt hMaps
    exact (dot2025FixedPhysicalParentAngleOnSameGraph P rho E phi psi A
      hCal1.1.1 hCal2.1.1 (hData1 0 h0).1 hPhys qt qs hqt hMaps).symm

end ProjectiveTwistorEinsteinGerms.Cards

end
