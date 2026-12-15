module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_roundtrip_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Helper: pointwise `f1ZIsAnalytic` from `f4FamilyIsAnalytic`. -/
private theorem roundtrip_family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

/-- Helper: constant family `fun _ => P` is `f4FamilyIsAnalytic`. -/
private theorem roundtrip_family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem restrict_roundtrip_sheaf_map {D E U V : Set F1PhasePt}
    {k : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap D E k Φ) (hU : U ⊆ D) (hV : V ⊆ E) :
    f1IsSheafLocalOpMap U V k Φ := by
  intro A B hAo hAc hAs hBo hBc hBs hM
  exact h A B hAo hAc (hAs.trans hU) hBo hBc (hBs.trans hV) hM

private theorem sheaf_map_with_identity_phase {U : Set F1PhasePt}
    {ψ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap U U ψ Φ) (hI : ∀ q ∈ U, Φ q = q) :
    f1IsSheafLocalOpMap U U ψ id := by
  intro A B hAo hAc hAs hBo hBc hBs hM
  have hPhi : Set.MapsTo Φ B A := by
    intro q hq
    rw [hI q (hBs hq)]
    exact hM hq
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h A B hAo hAc hAs hBo hBc hBs hPhi
  refine ⟨h1,h2,h3,h4,?_,h6,h7⟩
  intro m P hP
  obtain ⟨hAn,hPr⟩ := h5 m P hP
  exact ⟨hAn,fun q hq => by simpa only [hI q (hBs hq),id] using hPr q hq⟩

private theorem identity_phase_roundtrip_unit
    (hF : T_f_8_relative_normalized_inner_v1) (hLoc : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hU : IsOpen U) (hUc : f1IsConic U) (hSect : U ⊆ f1ConicSector)
    (hMono : ∀ (m : ℤ) (D V : Set F1PhasePt) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ D → f1ZIsAnalytic m D P → f1ZIsAnalytic m V P)
    (hCoord : ∀ i : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY i))
    (hψ : f1IsSheafLocalOpMap U U ψ id) :
    ∃ P, h4IsRoundtripUnitOnV1 U ψ P := by
  have hψU := hψ U U hU hUc Subset.rfl hU hUc Subset.rfl (Set.mapsTo_id U)
  let φ := fun _ : ℂ => ψ
  have hΔ0 (i : Fin 3) : f1ZIsAnalytic 0 U (f4CoordDiff φ 0 i) := by
    have hΨ := (hψU.2.2.2.2.1 0 (f1ZCoordY i) (hCoord i)).1
    exact hLoc.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 U 0 _ _ hΨ (hCoord i)
  have hΔ (i : Fin 3) : f4FamilyIsAnalytic 0 (Set.univ : Set ℂ) U (fun a => f4CoordDiff φ a i) :=
    roundtrip_family_const isOpen_univ (hΔ0 i)
  have hI := hF.2.2.2.2.2.2 ℂ Set.univ U φ isOpen_univ hU hUc hSect
    (fun _ _ V hVU hVo hVc => hψ V V hVo hVc hVU hVo hVc hVU (Set.mapsTo_id V)) hΔ
  let P := f1EulerInnerUnit (f4CoordDiff φ 0)
  obtain ⟨hFirst,hLeft,hRight,hAdj,_,hUnique⟩ := hI.2.2.1 (0 : ℂ) trivial
  refine ⟨P,roundtrip_family_eval hI.1 trivial,roundtrip_family_eval hI.2.1 trivial,
    hFirst,hLeft,hRight,hAdj,?_,hUnique⟩
  intro V hVo hVc hVU m A hA
  have hΔV (i : Fin 3) : f4FamilyIsAnalytic 0 (Set.univ : Set ℂ) V (fun a => f4CoordDiff φ a i) :=
    roundtrip_family_const isOpen_univ (hMono 0 U V _ hVo hVc hVU (hΔ0 i))
  have hSmall := hF.2.2.2.2.2.2 ℂ Set.univ V φ isOpen_univ hVo hVc (hVU.trans hSect)
    (fun _ _ V' hV' hV'o hV'c => hψ V' V' hV'o hV'c (hV'.trans hVU)
      hV'o hV'c (hV'.trans hVU) (Set.mapsTo_id V')) hΔV
  exact (hSmall.2.2.1 (0 : ℂ) trivial).2.2.2.2.1 m A hA


theorem S_h_4c2c_fixed_roundtrip_inner_units_v1_v1
    (hPhase : T_h_4c2c_actual_roundtrip_phase_parents_v1)
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hLoc : T_f_1_local_model_v1)
    (hF : T_f_8_relative_normalized_inner_v1) :
    T_h_4c2c_fixed_roundtrip_inner_units_v1 := by
  intro ι κ Lam O1 O2 h g k l C D hO1 hO2 hh hg hs ht hk hl
  obtain ⟨W,Z,hW,hZ,hPar⟩ := hPhase O1 O2 h g hO1 hO2 hh hg hs ht
  obtain ⟨_,_,_,_,hOp⟩ := hB2
  obtain ⟨hComp,_,_,_,_,_,hMono,_,hCoord,_⟩ := hOp
  refine ⟨W,Z,hW,hZ,?_⟩
  intro i j
  obtain ⟨Us,Ut,hUs,hUt,hSo,hSc,hSs,hTo,hTc,hTs,hScn,hTcn,hSscale,hTscale,hMapS,hMapT,hIdS,hIdT⟩ :=
    hPar i j
  have hSS : Us ⊆ O1.UOp i := fun q hq => (hSs hq).1
  have hTT : Ut ⊆ O2.UOp j := fun q hq => (hTs hq).1
  have hk' := restrict_roundtrip_sheaf_map (hk i j) hSS hTs
  have hl' := restrict_roundtrip_sheaf_map (hl j i) hTT hSs
  have hCompS := hComp Us Ut Us (k i j) (l j i) _ _ hTo hTc hTcn hTscale hMapS hk' hl'
  have hCompT := hComp Ut Us Ut (l j i) (k i j) _ _ hSo hSc hScn hSscale hMapT hl' hk'
  have hSectS := hSS.trans (hO1.2.2.2.2.1 i).1
  have hSectT := hTT.trans (hO2.2.2.2.2.1 j).1
  obtain ⟨P_s,hPs⟩ := identity_phase_roundtrip_unit hF hLoc hSo hSc hSectS hMono (hCoord Us hSo hSc).2.1
    (sheaf_map_with_identity_phase hCompS hIdS)
  obtain ⟨P_t,hPt⟩ := identity_phase_roundtrip_unit hF hLoc hTo hTc hSectT hMono (hCoord Ut hTo hTc).2.1
    (sheaf_map_with_identity_phase hCompT hIdT)
  exact ⟨Us,Ut,P_s,P_t,hUs,hUt,hSo,hSc,hSs,hTo,hTc,hTs,hMapS,hMapT,hIdS,hIdT,hPs,hPt⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
