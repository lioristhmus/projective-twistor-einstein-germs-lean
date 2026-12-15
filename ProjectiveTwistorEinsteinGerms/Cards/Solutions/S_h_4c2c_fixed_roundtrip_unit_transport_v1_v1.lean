module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_unit_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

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

private theorem conjugation_preimage_roundtrip
    (hLoc : T_f_1_local_model_v1) {U : Set F1PhasePt} (hU : IsOpen U)
    {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hAdj : f1ZIsAnalytic 0 U (f1ZAdjoint 0 P))
    (hP1 : f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne)
    (hQ : f1ZIsAnalytic 0 U Q) :
    let prod := f1ZProd 0 0
    let Q' := prod (prod (f1ZAdjoint 0 P) Q) P
    f1ZIsAnalytic 0 U Q' ∧ f1ZEqOn U (prod (prod P Q') (f1ZAdjoint 0 P)) Q := by
  intro prod Q'
  let V := f1ZAdjoint 0 P
  have hProd : ∀ {A B : F1ZSym}, f1ZIsAnalytic 0 U A → f1ZIsAnalytic 0 U B →
      f1ZIsAnalytic 0 U (prod A B) :=
    fun hA hB => hLoc.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 0 _ _ hA hB
  have hc : ∀ {A B C D : F1ZSym}, f1ZEqOn U A B → f1ZEqOn U C D →
      f1ZEqOn U (prod A C) (prod B D) :=
    fun hA hC => hLoc.2.2.2.2.2.2.2.2.2.2.2.1 U hU 0 0 _ _ _ _ hA hC
  have hAssoc : ∀ {A B C : F1ZSym}, f1ZIsAnalytic 0 U A → f1ZIsAnalytic 0 U B →
      f1ZIsAnalytic 0 U C → f1ZEqOn U (prod (prod A B) C) (prod A (prod B C)) :=
    fun hA hB hC => hLoc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U 0 0 0 _ _ _ hA hB hC
  have hL1 : f1ZEqOn U (prod f1ZOne Q) Q :=
    hLoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U 0 Q hQ
  have hR1 : f1ZEqOn U (prod Q f1ZOne) Q :=
    hLoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U 0 Q hQ
  have hPVP := hAssoc hP (hProd hAdj hQ) hP
  have hPV := hAssoc hP hAdj hQ
  have hPVQ : f1ZEqOn U (prod P (prod V Q)) Q := fun d p hp =>
    ((hPV d p hp).symm.trans (hc hP1 (fun _ _ _ => rfl) d p hp)).trans (hL1 d p hp)
  have hEq : f1ZEqOn U (prod P Q') (prod Q P) := fun d p hp =>
    (hPVP d p hp).symm.trans (hc hPVQ (fun _ _ _ => rfl) d p hp)
  refine ⟨hProd (hProd hAdj hQ) hP,?_⟩
  intro d p hp
  exact (hc hEq (fun _ _ _ => rfl) d p hp).trans
    ((hAssoc hQ hP hAdj d p hp).trans ((hc (fun _ _ _ => rfl) hP1 d p hp).trans (hR1 d p hp)))

private theorem same_unit_of_coordinate_implementers
    (hQuant : T_h_4a_sheaf_contact_quant_v1) (hContracts : T_h_4a_closed_star_and_contracts_v1)
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (hSector : U ⊆ f1ConicSector)
    {P Q : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hPi : f1FirstUnitClass U P)
    (hPl : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne)
    (hPr : f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne)
    (hQ : f1ZIsAnalytic 0 U Q) (hQi : f1FirstUnitClass U Q)
    (hQl : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 Q) Q) f1ZOne)
    (hCoord : ∀ i : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY i))
    (hEq : ∀ i : Fin 3, f1ZEqOn U
      (f1ZProd 0 0 (f1ZProd 0 0 P (f1ZCoordY i)) (f1ZAdjoint 0 P))
      (f1ZProd 0 0 (f1ZProd 0 0 Q (f1ZCoordY i)) (f1ZAdjoint 0 Q))) :
    f1ZEqOn U Q P := by
  have hAlg := hB2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,hMono,_⟩ := hAlg
  have hId : f1IsSheafLocalOpMap U U id id := by
    intro A B _ _ _ hBo hBc _ hMap
    exact ⟨fun p q h d w hw => h d w (hMap hw),fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
      fun m r hr => by
        change f1ZIsAnalytic m B r ∧ ∀ q ∈ B, f1Principal m r q = f1Principal m r q
        exact ⟨hMono m A B r hBo hBc hMap hr,fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨hAd,hVal⟩ := hContracts.2.2.1 U P hU hUc hSector hP hPi hPl hPr
  let hId' : ℂ → F1ZSym → F1ZSym := fun _ R => R
  let Ad := fun (_ : ℂ) => h4AdUnit U P
  have hFamily (i : Fin 3) : h2FamilyIsAnalytic 0 (Set.univ : Set ℂ) U
      (fun t => Ad t (hId' t (f1ZCoordY i))) :=
    roundtrip_family_const isOpen_univ
      ((hAd U U hU hUc Subset.rfl hU hUc Subset.rfl (Set.mapsTo_id U)).2.2.2.2.1 _ _ (hCoord i)).1
  obtain ⟨R,_,_,hR⟩ :=
    hQuant.2 ℂ Set.univ U U (fun _ => id) (fun _ => id) hId' hId' Ad
      isOpen_univ hU hUc hSector hU hUc hSector
      (fun _ _ => ⟨continuousOn_id,continuousOn_id,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
        Set.mapsTo_id U,Set.mapsTo_id U,fun _ _ => rfl,fun _ _ => rfl⟩)
      (fun _ _ => hId) (fun _ _ => hId) (fun _ _ => hAd)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hFamily
  have hRP := (hR (0 : ℂ) (Set.mem_univ _)).2.2.2.2 P hP hPi hPl
    (fun i => (hVal U 0 (f1ZCoordY i) hU hUc Subset.rfl (hCoord i)).1)
  have hRQ := (hR (0 : ℂ) (Set.mem_univ _)).2.2.2.2 Q hQ hQi hQl
    (fun i d q hq => ((hVal U 0 (f1ZCoordY i) hU hUc Subset.rfl (hCoord i)).1 d q hq).trans (hEq i d q hq))
  exact fun d q hq => (hRQ d q hq).trans (hRP d q hq).symm

private theorem transport_roundtrip_unit
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1) (hLoc : T_f_1_local_model_v1)
    (hQuant : T_h_4a_sheaf_contact_quant_v1) (hContracts : T_h_4a_closed_star_and_contracts_v1)
    {Us Ut : Set F1PhasePt}
    (hSo : IsOpen Us) (hSc : f1IsConic Us)
    (hTo : IsOpen Ut) (hTc : f1IsConic Ut) (hSector : Ut ⊆ f1ConicSector)
    {k l : F1ZSym → F1ZSym} {Φ Ψ : F1PhasePt → F1PhasePt} {Ps Pt : F1ZSym}
    (hMapT : Set.MapsTo Φ Ut Us)
    (hK : f1IsLocalOpMap Us Ut k (fun f q => f (Φ q)))
    (hL : f1IsLocalOpMap Ut Us l (fun f q => f (Ψ q)))
    (hPs : h4IsRoundtripUnitOnV1 Us (l ∘ k) Ps)
    (hPt : h4IsRoundtripUnitOnV1 Ut (k ∘ l) Pt) :
    f1ZEqOn Ut (k Ps) Pt := by
  have hAlg := hB2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,hCoords,hProd,_,hCongr,_⟩ := hAlg
  obtain ⟨hPsA,hPsAdj,hPsFirst,hPsLeft,_,_,hAdS,_⟩ := hPs
  obtain ⟨hPtA,hPtAdj,hPtFirst,hPtLeft,hPtRight,_,hAdT,_⟩ := hPt
  obtain ⟨hKcon,hKone,_,_,hKAn,hKprod,hKadj⟩ := hK
  obtain ⟨hLcon,_,_,_,hLAn,_,_⟩ := hL
  have prodEq {A B C D : F1ZSym} (hAB : f1ZEqOn Ut A B) (hCD : f1ZEqOn Ut C D) :
      f1ZEqOn Ut (f1ZProd 0 0 A C) (f1ZProd 0 0 B D) :=
    hCongr Ut 0 0 A B C D hTo hAB hCD
  have hkPs := hKAn 0 Ps hPsA
  have hkFirst : f1FirstUnitClass Ut (k Ps) :=
    ⟨hkPs.1.1,fun q hq => (hkPs.2 q hq).trans (hPsFirst.2 (Φ q) (hMapT hq))⟩
  have hAdjEq := hKadj 0 Ps hPsA
  have hkLeft : f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 (k Ps)) (k Ps)) f1ZOne := by
    have h1 := prodEq hAdjEq (fun _ _ _ => rfl : f1ZEqOn Ut (k Ps) (k Ps))
    have h2 := hKprod 0 0 (f1ZAdjoint 0 Ps) Ps hPsAdj hPsA
    have h3 := hKcon _ _ hPsLeft
    intro d q hq
    exact (h1 d q hq).symm.trans ((h2 d q hq).symm.trans ((h3 d q hq).trans (hKone d q hq)))
  have hCoord := (hCoords Ut hTo hTc).2.1
  apply same_unit_of_coordinate_implementers hQuant hContracts hB2 hTo hTc hSector
    hPtA hPtFirst hPtLeft hPtRight hkPs.1 hkFirst hkLeft hCoord
  intro i
  let B := f1ZCoordY i
  let B' := f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Pt) B) Pt
  obtain ⟨hB',hPre⟩ := conjugation_preimage_roundtrip hLoc hTo hPtA hPtAdj hPtRight (hCoord i)
  let A := l B'
  have hA : f1ZIsAnalytic 0 Us A := (hLAn 0 B' hB').1
  have hEqT := hAdT Ut hTo hTc Subset.rfl 0 B' hB'
  have hkA : f1ZEqOn Ut (k A) B := fun d q hq => (hEqT d q hq).trans (hPre d q hq)
  have hEqS := hAdS Us hSo hSc Subset.rfl 0 A hA
  have hS := hKcon _ _ hEqS
  have hSA : f1ZIsAnalytic 0 Us (f1ZProd 0 0 Ps A) := hProd 0 0 Us Ps A hPsA hA
  have hP1 := hKprod 0 0 (f1ZProd 0 0 Ps A) (f1ZAdjoint 0 Ps) hSA hPsAdj
  have hP2 := prodEq (prodEq (fun _ _ _ => rfl : f1ZEqOn Ut (k Ps) (k Ps)) hkA) hAdjEq
  have hP3 := prodEq (hKprod 0 0 Ps A hPsA hA)
    (fun _ _ _ => rfl : f1ZEqOn Ut (k (f1ZAdjoint 0 Ps)) (k (f1ZAdjoint 0 Ps)))
  have hComm := hKcon _ _ (hLcon _ _ hkA)
  have hFinal := hAdT Ut hTo hTc Subset.rfl 0 B (hCoord i)
  intro d q hq
  exact (hFinal d q hq).symm.trans ((hComm d q hq).symm.trans
    ((hS d q hq).trans ((hP1 d q hq).trans ((hP3 d q hq).trans (hP2 d q hq)))))

theorem S_h_4c2c_fixed_roundtrip_unit_transport_v1_v1
    (hInner : T_h_4c2c_fixed_roundtrip_inner_units_v1)
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hLoc : T_f_1_local_model_v1)
    (hQuant : T_h_4a_sheaf_contact_quant_v1)
    (hContracts : T_h_4a_closed_star_and_contracts_v1) :
    T_h_4c2c_fixed_roundtrip_unit_transport_v1 := by
  intro ι κ Lam O1 O2 h g k l C D hO1 hO2 hh hg hs ht hk hl
  obtain ⟨W,Z,hW,hZ,hPar⟩ := hInner O1 O2 h g k l hO1 hO2 hh hg hs ht hk hl
  refine ⟨W,Z,hW,hZ,?_⟩
  intro i j
  obtain ⟨Us,Ut,Ps,Pt,hUs,hUt,hSo,hSc,hSs,hTo,hTc,hTs,hMapS,hMapT,hIdS,hIdT,hPs,hPt⟩ :=
    hPar i j
  have hSS : Us ⊆ O1.UOp i := fun q hq => (hSs hq).1
  have hTT : Ut ⊆ O2.UOp j := fun q hq => (hTs hq).1
  have hk' := (hk i j) Us Ut hSo hSc hSS hTo hTc hTs hMapT
  have hl' := (hl j i) Ut Us hTo hTc hTT hSo hSc hSs hMapS
  have hSectT := hTT.trans (hO2.2.2.2.2.1 j).1
  have hMove := transport_roundtrip_unit hB2 hLoc hQuant hContracts hSo hSc hTo hTc hSectT
    hMapT hk' hl' hPs hPt
  exact ⟨Us,Ut,Ps,Pt,hUs,hUt,hSo,hSc,hSs,hTo,hTc,hTs,hMapS,hMapT,hIdS,hIdT,hPs,hPt,hMove⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
