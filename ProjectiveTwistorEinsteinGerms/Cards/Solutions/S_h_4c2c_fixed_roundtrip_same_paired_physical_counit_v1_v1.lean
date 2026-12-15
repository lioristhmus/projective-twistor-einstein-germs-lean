module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_same_paired_physical_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_counit_on_designated_pairs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_same_paired_operators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_actual_rooted_module_cell_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_marked_phase_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_actual_operator_doubles_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_normalized_physicality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_saturated_identity_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_all_designated_physical_hom_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem h4c2_f1PhaseToContact_contactToPhase_overlap (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


private lemma ar_atlasSame_refl {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem designated_middle_angle
    (hWhole : T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1)
    (hMark : T_h_4c2c_fixed_roundtrip_marked_phase_points_v1) :
  ∀ {Lam : ℂ} {ι κ : Type} {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom (ι) (κ)} {g : CalibratedAffineHom (κ) (ι)}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym},
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine I
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    CalibratedAffineComparisonGermEq D D (h4CompAffHom C g h) (idCalibratedAffineHom D) →
    h.base 0 = 0 → g.base 0 = 0 →
    ∀ (W : ι → Set P9Pt) (Z : κ → Set P9Pt),
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} →
      IsAtlasNbhd D.U D.O D.phi Z {p | ∃ a b z, p = D.Q 0 a b z} →
      let Ψ := fun c b => opCompPhaseMap I g c b
      let A := fun b c => h4RoundtripPhaseSideV1 O I h g W b c
      let B := fun b c => h4RoundtripPhaseSideV1 I O g h Z c b
      let X := fun b c => A b c ∩ Ψ c b ⁻¹' B b c
      ∀ (i b : ι) (j : κ) (u v : ℂ × ℂ) (Patch : Set P9Pt),
        let σ := O.modPatch i
        let τ := O.modPatch b
        let γ := I.modPatch j
        let p := O.Q 0 σ.1 σ.2 u
        let p' := O.Q 0 τ.1 τ.2 v
        let q := f1ContactToPhase (atlasCoord O.phiY p' b) 1
        ((∀ s t z, AtlasInChart I.OY (I.Q 0 s t z) j →
          atlasCoord I.phiY (I.Q 0 s t z) j ∈ Patch →
          (s ≠ γ.1 → z.1 ≠ 0) ∧ (t ≠ γ.2 → z.2 ≠ 0))) →
        AtlasInChart O.OY p i → AtlasInChart O.OY p' b →
        AtlasSame O.OY O.phiY p p' → q ∈ X b j → f1PhaseToContact (Ψ j b q) ∈ Patch →
        ∃ w : ℂ × ℂ,
          let r := I.Q 0 γ.1 γ.2 w
          AtlasInChart I.OY r j ∧
          AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f p r ∧
          AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f p' r ∧
          AtlasMapsTo I.OY I.phiY O.OY O.phiY g.Vsrc g.f r p ∧
          AtlasMapsTo I.OY I.phiY O.OY O.phiY g.Vsrc g.f r p' ∧
          (w,(1 : ℂ)) ∈ h4ModTgtAtV1 O I h 0 i j ∧
          (w,(1 : ℂ)) ∈ h4ModTgtAtV1 O I h 0 b j ∧
          (u,(1 : ℂ)) ∈ h4ModTgtAtV1 I O g 0 j i ∧
          (v,(1 : ℂ)) ∈ h4ModTgtAtV1 I O g 0 j b := by
  intro Lam ι κ O I rho E phi psi h g k l C D hO hI hh hg hCalh hCalg hId hId' h0 g0 W Z hW hZ
    Ψ A B X i b j u v Patch σ τ γ p p' q hPatch hi hb hp hbX hbPatch
  have hCalO : IsCalibratedAffineObject Lam C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCalI : IsCalibratedAffineObject Lam D := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtO := hCalO.1.1
  have hAtI := hCalI.1.1
  have hSkyI := hCalI.1.2.2.2.self_of_nhds
  have hFwd := hCalh.2.2.2.2.2.1
  have hWholeB := hWhole O I h g k l hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ
  have hRead := hMark O I h g k l hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ
  have hReadInv := hMark I O g h l k hI hO hg hh hCalg hCalh hId' g0 h0 Z W hZ hW
  obtain ⟨W0,hW0,_,hModO,_⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W1,hW1,_,hModI,_⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStdO := hModO 0 (mem_of_mem_nhds hW0)
  have hStdI := hModI 0 (mem_of_mem_nhds hW1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hSkyMap⟩ := hCalh
  obtain ⟨r1,r2,hImage⟩ := hSkyMap.self_of_nhds
  let s := (r1 τ.1 v.1).1
  let t := (r2 τ.2 v.2).1
  let z := ((r1 τ.1 v.1).2,(r2 τ.2 v.2).2)
  let r0 := I.Q 0 s t z
  let x := atlasCoord O.phiY p' b
  have hMap : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f p' r0 := by
    have hActual : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f p' (I.Q (h.base 0) s t z) :=
      (hImage τ.1 τ.2 v).1
    rw [h0] at hActual
    exact hActual
  have hSide : q ∈ h4RoundtripPhaseSideV1 O I h g W b j := hbX.1
  dsimp only [q,h4RoundtripPhaseSideV1,Set.mem_ofPred_eq] at hSide
  simp only [h4c2_f1PhaseToContact_contactToPhase_overlap _ one_ne_zero] at hSide
  have hj0 : AtlasInChart I.OY r0 j := by
    obtain ⟨w,hw,hwV,hwF⟩ := hMap
    have hBp : AtlasSame O.OY O.phiY p' (b,x) := ⟨hb,rfl⟩
    have hBb := ar_atlasSame_trans hAtO (ar_atlasSame_symm hAtO hBp) hw
    have ht := ar_atlasSame_trans hAtI (hFwd.1 (b,x) w hSide.2.2.1 hwV hBb) hwF
    exact (h4c2_atlasInChart_of_same hAtI ht hSide.2.2.2.2.1).1
  have hRound := hWholeB b j τ.1 τ.2 v s t z hb hj0 hMap
  have hYe := hRound.2.2.2.2 1 one_ne_zero
  have hμ : (h.unit b j x)⁻¹ * 1 ≠ 0 := mul_ne_zero (inv_ne_zero hRound.2.1) one_ne_zero
  have hPatchY : atlasCoord I.phiY r0 j ∈ Patch := by
    change f1PhaseToContact (opCompPhaseMap I g j b (f1ContactToPhase x 1)) ∈ Patch at hbPatch
    rw [hYe.2.2.2,h4c2_f1PhaseToContact_contactToPhase_overlap _ hμ] at hbPatch
    exact hbPatch
  obtain ⟨h₁,h₂⟩ := hPatch s t z hj0 hPatchY
  let w := p1p1Coord (s,t) γ z
  let r := I.Q 0 γ.1 γ.2 w
  have hr := hSkyI.1 _ _ _ _ _ _ (h4c1_p1p1Same_coord (s,t) γ z h₁ h₂)
  have hj : AtlasInChart I.OY r j := (h4c2_atlasInChart_of_same hAtI hr hj0).1
  have hmB : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f p' r := by
    obtain ⟨e,he,hV,hf⟩ := hMap
    exact ⟨e,he,hV,ar_atlasSame_trans hAtI hf hr⟩
  have hmI : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f p r := by
    obtain ⟨e,he,hV,hf⟩ := hmB
    exact ⟨e,ar_atlasSame_trans hAtO hp he,hV,hf⟩
  have hui : (u,(1 : ℂ)) ∈ O.modDom 0 i := (hStdO.2.1 i u 1).2 ⟨one_ne_zero,hi⟩
  have hvb : (v,(1 : ℂ)) ∈ O.modDom 0 b := (hStdO.2.1 b v 1).2 ⟨one_ne_zero,hb⟩
  have hwj : (w,(1 : ℂ)) ∈ I.modDom 0 j := (hStdI.2.1 j w 1).2 ⟨one_ne_zero,hj⟩
  have hRi := hRead i j u w hui hwj hi hj hmI
  have hRb := hRead b j v w hvb hwj hb hj hmB
  have hFi := hReadInv j i w u hwj hui hj hi hRi.1
  have hFb := hReadInv j b w v hwj hvb hj hb hRb.1
  exact ⟨w,hj,hmI,hmB,hRi.1,hRb.1,hFi.2.2.2.2.1,hFb.2.2.2.2.1,hRi.2.2.2.2.1,hRb.2.2.2.2.1⟩

private lemma angular_vec {u : H3ModQ} : (![u 0,u 1] : H3ModQ) = u := by
  funext i
  fin_cases i <;> rfl

private lemma cone_mono {A B : Set H3ModQ} (h : A ⊆ B) : h1SymbolCone A ⊆ h1SymbolCone B :=
  fun _ hp => ⟨h hp.1,hp.2⟩

private lemma mod_analytic_mono {d : ℤ} {B : Set H3ModQ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h : opModIsAnalytic d W v) (hB : IsOpen B) (hBW : h1SymbolCone B ⊆ W) :
    opModIsAnalytic d (h1SymbolCone B) v := by
  have hsub : opModToH3Set (h1SymbolCone B) ⊆ opModToH3Set W := fun _ hp => hBW hp
  have hopen : IsOpen (opModToH3Set (h1SymbolCone B)) := by
    change IsOpen ({pt : H3ModPt | (![pt.1 0,pt.1 1] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    simp only [angular_vec]
    change IsOpen ((Prod.fst : H3ModPt → H3ModQ) ⁻¹' B ∩ (Prod.snd : H3ModPt → ℂ) ⁻¹' {t | t ≠ 0})
    exact (hB.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  exact ⟨fun k hk pt hpt => h.1 k hk pt (hBW hpt),hopen,
    fun qt hqt c hc => ⟨hqt.1,mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(h.2.2.2.2.1 r).1.mono hsub,fun qt hqt c hc => (h.2.2.2.2.1 r).2 qt (hsub hqt) c hc⟩,
    fun K hKc hKW => h.2.2.2.2.2 K hKc (hKW.trans hsub)⟩

private lemma h4s_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

private theorem h4c2_f1ContactToPhase_smul_overlap (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem chosen_module_at_mark {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hMod,_⟩ := hO
  obtain ⟨W,hW,_,hStd,_⟩ := hMod
  exact hStd 0 (mem_of_mem_nhds hW)

private def rebase_same_standard
    {ι : Type} {O : IndependentOperatorTuple ι} {x y : MPt} {i j : ι}
    {V : Set H3ModQ} {phase phaseInv : F1PhasePt → F1PhasePt} {iso inv : OpModSec → OpModSec}
    (hx : x = y) (hi : i = j) (A : H1RetainedPhysicalStraighteningV1 O x i V phase phaseInv iso inv) :
    H1RetainedPhysicalStraighteningV1 O y j V phase phaseInv iso inv := by
  subst y
  subst j
  exact A

private theorem covered_by_guarded_module_charts
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {U : ι → Set P9Pt}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hGuard : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ U i) :
    h4c2c_chartsCoverSky O x id U := by
  intro a b z
  obtain ⟨i,ha,hb,hi⟩ := hStd.2.2.2.1 a b z
  exact ⟨i,ha,hb,hi,hGuard _ _ _ _ hi⟩

private theorem physical_pairs_of_same_quantizer
    (hFinite : T_h_4c2c_all_designated_physical_hom_parents_v1)
    (hLocal : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {T : ι → ι → κ → κ → F1ZSym}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hQ : h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h 1 k)
    (hT : h4c2cHasOperatorOverlapUnits O1 O2 h k T)
    (h0 : h.base 0 = 0) :
    ∀ i j q, (q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j →
      ∃ P : H4FinitePhysicalParentV1 O1 O2 h k, P.i = i ∧ P.j = j ∧ P.center = q := by
  obtain ⟨hPhysical,hSrc,hTgt,_,_,hk⟩ := hQ
  have ⟨hAn,_,_,_,_,_,_,_,_,_,_,_,_,hGraph⟩ := hPhysical
  have hLoc1 := (hLocal.1 O1 hO1).self_of_nhds
  have hLoc2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0) :=
    h0.symm ▸ (hLocal.1 O2 hO2).self_of_nhds
  have hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0) := h0.symm ▸ chosen_module_at_mark hO2
  exact (hFinite O1 O2 h 1 k hO1 hO2 hPhysical hk hAn.continuousAt hGraph hLoc1 hLoc2
    (covered_by_guarded_module_charts (chosen_module_at_mark hO1) hSrc)
    (covered_by_guarded_module_charts hStd2 hTgt) T hT.1).1

private theorem rooted_module_on_same_refined_cells
    (hCells : T_h_4c2c_fixed_roundtrip_actual_rooted_module_cell_v1)
    (hWhole : T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1)
    (hMark : T_h_4c2c_fixed_roundtrip_marked_phase_points_v1)
    (hGeo : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    {ι κ ν α β : Type} [Fintype ν] [Fintype α] [Fintype β] {Lam : ℂ}
    (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
    (R S : IndependentOperatorTuple ν) (outer : ν → ι) (mid : ν → κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym)
    (T : ι → ι → κ → κ → F1ZSym) (G : κ → κ → ι → ι → F1ZSym)
    (P : ι → κ → F1ZSym)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hI : IsIndependentOperatorObjectV2 Lam I)
    (hR : IsIndependentOperatorObjectV2 Lam R)
    (hRef : IsOpFiniteRefinementV2 O R outer)
    (hh : h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k)
    (hg : h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l)
    (hT : h4c2cHasOperatorOverlapUnits O I h k T)
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine I) h)
    (hD : IsCalibratedAffineComparison (opToCalibratedAffine I) (opToCalibratedAffine O) g)
    (hRT : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom (opToCalibratedAffine I) h g) (idCalibratedAffineHom (opToCalibratedAffine O)))
    (hRT' : CalibratedAffineComparisonGermEq (opToCalibratedAffine I) (opToCalibratedAffine I)
      (h4CompAffHom (opToCalibratedAffine O) g h) (idCalibratedAffineHom (opToCalibratedAffine I)))
    (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
    {keepO : MPt → ι → H3ModQ → Prop} {keepI : MPt → κ → H3ModQ → Prop}
    (NO : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) keepO)
    (NI : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => (0 : MPt)) keepI)
    (hTo : h4HasSliceGluedModuleMapsV1 O I h k T NO (h0.symm ▸ NI))
    (hFrom : h4HasSliceGluedModuleMapsV1 I O g l G NI (g0.symm ▸ NO))
    (hRev : ∀ j i u, (u,(1 : ℂ)) ∈ h4ModTgtAtV1 I O g 0 j i →
      ∃ Q : H4FinitePhysicalParentV1 I O g l, Q.i = j ∧ Q.j = i ∧ Q.center = u)
    (W₀ : ι → Set P9Pt) (Z₀ : κ → Set P9Pt)
    (hW₀ : IsAtlasNbhd O.UY O.OY O.phiY W₀ {p | ∃ a b z, p = O.Q 0 a b z})
    (hZ₀ : IsAtlasNbhd I.UY I.OY I.phiY Z₀ {p | ∃ a b z, p = I.Q 0 a b z})
    (hDiag : ∀ b j (B : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) NO (h0.symm ▸ NI)),
      B.P.i = b → B.P.j = j → ∀ z ∈ B.window,
      ∀ (N_s N_t : Set H3ModQ), IsOpen N_s → IsOpen N_t → B.P.angle z ∈ N_s → z ∈ N_t →
      ∃ V_s V_t : Set H3ModQ, IsOpen V_s ∧ IsOpen V_t ∧ B.P.angle z ∈ V_s ∧ z ∈ V_t ∧
        V_s ⊆ N_s ∧ V_t ⊆ N_t ∧ V_s ⊆ B.P.source ∧ V_t ⊆ B.window ∧
        MapsTo B.P.angle V_t V_s ∧ MapsTo B.P.angleInv V_s V_t ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone V_s) v → opModEqOn (h1SymbolCone V_s)
          ((Classical.choose (Classical.choose_spec hFrom)) j b
            ((Classical.choose (Classical.choose_spec hTo)) b j v)) (O.modAct 0 b (P b j) v))
    (hROp : ∀ a b, R.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b})
    (hRphi : ∀ a b, R.phiY a b = O.phiY (outer a) (outer b))
    (hSafe : ∀ a s t z, AtlasInChart I.OY (I.Q 0 s t z) (mid a) →
      atlasCoord I.phiY (I.Q 0 s t z) (mid a) ∈ S.UY a →
      (s ≠ (I.modPatch (mid a)).1 → z.1 ≠ 0) ∧ (t ≠ (I.modPatch (mid a)).2 → z.2 ≠ 0))
    (hPaired : ∀ b q, q ∈ {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.UY b} →
      f1PhaseToContact (opCompPhaseMap I g (mid b) (outer b) q) ∈ S.UY b)
    (hGuard : ∀ a b q, q ∈ R.OOp b a →
      q ∈ (h4RoundtripPhaseSideV1 O I h g W₀ (outer b) (mid b) ∩
        opCompPhaseMap I g (mid b) (outer b) ⁻¹' h4RoundtripPhaseSideV1 I O g h Z₀ (mid b) (outer b)) ∧
      opCompPhaseMap I g (mid b) (outer b) q ∈ I.O3Op (mid b) (mid b) (mid b) ∩
        opCompDov O I h (outer b) (outer a) (mid b) (mid b))
    (hGuardSub : ∀ a b, R.OOp b a ⊆ opCompDtgt I O g (mid b) (outer b))
    (hP : ∀ b j, f1ZIsAnalytic 0 (h4RoundtripPhaseSideV1 O I h g W₀ b j ∩
        opCompPhaseMap I g j b ⁻¹' h4RoundtripPhaseSideV1 I O g h Z₀ j b) (P b j))
    (hAct : ∀ x b, R.modAct x b = O.modAct x (outer b)) (hTau : ∀ x b a, R.tauMod x b a = O.tauMod x (outer b) (outer a)) :
    let F := Classical.choose (Classical.choose_spec hTo)
    let H := Classical.choose (Classical.choose_spec hFrom)
    let U := fun a b => f1ZProd 0 0
      (l (mid b) (outer b) (f1ZProd 0 0 (f1ZAdjoint 0 (I.COp (mid b) (mid b) (mid b)))
        (f1ZAdjoint 0 (T (outer b) (outer a) (mid b) (mid b))))) (P (outer b) (mid b))
    ∀ a b W_src W_tgt,
      OpCompModPair R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v →
      opModEqOn W_tgt (H (mid b) (outer b) (F (outer a) (mid b) v))
        (R.modAct 0 b (U a b) (R.tauMod 0 b a v)) := by
  intro F H U a b Ws Wt hPair d v hv n pt hpt
  let i := outer a
  let o := outer b
  let j := mid b
  let e := idCalibratedAffineHom (opToCalibratedAffine R)
  let W := R.OOp b a
  let V := I.O3Op j j j ∩ opCompDov O I h o i j j
  let N := {z : H3ModQ | ((z 0,z 1),(1 : ℂ)) ∈ Ws}
  have hRCal : IsCalibratedAffineObject Lam (opToCalibratedAffine R) := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRAt := hRCal.1.1
  have hOAt := hOCal.1.1
  have hN : IsOpen N := hPair.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hNW : h1SymbolCone N ⊆ Ws := by
    intro p hp
    have h1 : (p.1,(1 : ℂ)) ∈ Ws := hp.1
    simpa using (hPair.2.1 _ h1).2 p.2 hp.2
  have hdt := hPair.2.2.2.2.2.1 hpt
  obtain ⟨u,hu,hMap⟩ := hPair.2.2.2.2.2.2 pt hpt
  let r_s := R.Q 0 (R.modPatch a).1 (R.modPatch a).2 u
  let r_t := R.Q 0 (R.modPatch b).1 (R.modPatch b).2 pt.1
  let p_s := O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u
  let p_t := O.Q 0 (O.modPatch o).1 (O.modPatch o).2 pt.1
  have hs : AtlasInChart R.OY r_s a := (hPair.2.2.1 hu).1.2.1
  have ht : AtlasInChart R.OY r_t b := hdt.1.2.1
  have hSame : AtlasSame R.OY R.phiY r_s r_t := by
    obtain ⟨r,hr,_,he⟩ := hMap
    exact ar_atlasSame_trans hRAt hr he
  have hSper : AtlasSame R.OY R.phiY (a,atlasCoord R.phiY r_s a) (b,atlasCoord R.phiY r_t b) :=
    ar_atlasSame_trans hRAt (ar_atlasSame_symm hRAt (show AtlasSame R.OY R.phiY r_s
      (a,atlasCoord R.phiY r_s a) from ⟨hs,rfl⟩))
      (ar_atlasSame_trans hRAt hSame (show AtlasSame R.OY R.phiY r_t (b,atlasCoord R.phiY r_t b) from ⟨ht,rfl⟩))
  have hOldS : AtlasSame O.OY O.phiY (i,atlasCoord R.phiY r_s a) p_s := by
    have hsy := (hRef.2.2.2.2.1.self_of_nhds (R.modPatch a).1 (R.modPatch a).2 u).2 a hs
    have he := (hRef.1 a).1
    simpa only [r_s,p_s,i,he] using hsy.1
  have hOldT : AtlasSame O.OY O.phiY (o,atlasCoord R.phiY r_t b) p_t := by
    have hsy := (hRef.2.2.2.2.1.self_of_nhds (R.modPatch b).1 (R.modPatch b).2 pt.1).2 b ht
    have he := (hRef.1 b).1
    simpa only [r_t,p_t,o,he] using hsy.1
  have ha : AtlasInChart O.OY p_s i := (ar_atlasSame_symm hOAt hOldS).1
  have hb : AtlasInChart O.OY p_t o := (ar_atlasSame_symm hOAt hOldT).1
  have hSameOld : AtlasSame O.OY O.phiY p_s p_t := by
    apply ar_atlasSame_trans hOAt (ar_atlasSame_symm hOAt hOldS)
    apply ar_atlasSame_trans hOAt _ hOldT
    refine ⟨(hRef.2.1 a b).1 hSper.1,?_⟩
    change O.phiY (outer a) (outer b) (atlasCoord R.phiY r_s a) = atlasCoord R.phiY r_t b
    rw [← hRphi a b]
    exact hSper.2
  have hOldCoord : atlasCoord O.phiY p_t o = atlasCoord R.phiY r_t b := (ar_atlasSame_symm hOAt hOldT).2
  let q := f1ContactToPhase (atlasCoord O.phiY p_t o) 1
  have hqW : q ∈ W := by
    change q ∈ R.OOp b a
    rw [hROp b a]
    refine ⟨one_ne_zero,?_⟩
    change f1PhaseToContact (f1ContactToPhase _ 1) ∈ R.OY b a
    rw [h4c2_f1PhaseToContact_contactToPhase_overlap _ one_ne_zero,hOldCoord]
    exact (ar_atlasSame_symm hRAt hSper).1
  have hMid := hGuard a b q hqW
  have hqL : q ∈ {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.UY b} := by
    have hey : q ∈ {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY b a} := by rwa [← hROp b a]
    exact ⟨hey.1,(hRAt.2.1 b a).2 hey.2⟩
  obtain ⟨w,hw,hm1,hm2,_,_,hm3,hm4,_,_⟩ :=
    designated_middle_angle hWhole hMark hO hI hh hg hC hD hRT hRT' h0 g0 W₀ Z₀ hW₀ hZ₀
      i o j u pt.1 (S.UY b) (hSafe b) ha hb hSameOld hMid.1 (hPaired b q hqL)
  have hMarkS : (pt.1,(1 : ℂ)) ∈ O.modDom 0 o := by
    obtain ⟨U,hU,_,hStd,_⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ((hStd 0 (mem_of_mem_nhds hU)).2.1 o pt.1 1).2 ⟨one_ne_zero,hb⟩
  have hMarkT : (w,(1 : ℂ)) ∈ I.modDom 0 j := by
    obtain ⟨U,hU,_,hStd,_⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ((hStd 0 (mem_of_mem_nhds hU)).2.1 j w 1).2 ⟨one_ne_zero,hw⟩
  have hm := hMark O I h g k l hO hI hh hg hC hD hRT h0 g0 W₀ Z₀ hW₀ hZ₀
    o j pt.1 w hMarkS hMarkT hb hw hm2
  have hActV := (hm.2.2.2.2.2 1 one_ne_zero).2.2.2
  have hV : IsOpen V ∧ f1IsConic V := by
    have hs := (hGeo hO hI hh).2 o i j j
    exact ⟨(hI.1.2.2.1 j j j).1.inter hs.2.1,
      fun q hq c hc => ⟨(hI.1.2.2.1 j j j).2.1 q hq.1 c hc,hs.2.2.1 q hq.2 c hc⟩⟩
  have hScale : h1SymbolSkyLift I 0 j (w,1) ∈ V := by
    let y := atlasCoord I.phiY (I.Q 0 (I.modPatch j).1 (I.modPatch j).2 w) j
    let c := (h.unit o j (atlasCoord O.phiY p_t o))⁻¹ * 1
    have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hm.2.1) one_ne_zero
    have hyc : opCompPhaseMap I g j o q = f1ContactToPhase y c := hActV
    have hqV : f1ContactToPhase y c ∈ V := by
      rw [← hyc]
      exact hMid.2
    have hs := hV.2 _ hqV c⁻¹ (inv_ne_zero hc)
    change f1ContactToPhase y 1 ∈ V
    rw [h4c2_f1ContactToPhase_smul_overlap y c c⁻¹,inv_mul_cancel₀ hc] at hs
    exact hs
  have hNu : (![u.1,u.2] : H3ModQ) ∈ N := by
    have ht0 : pt.2 ≠ 0 := (hPair.2.1 _ hu).1
    simpa [N,ht0] using (hPair.2.1 _ hu).2 pt.2⁻¹ (inv_ne_zero ht0)
  have hP' : f1ZIsAnalytic 0 W (P o j) :=
    h4s_f1ZIsAnalytic_mono (hR.1.2.1 b a).1 (hR.1.2.1 b a).2.1
      (fun q hq => (hGuard a b q hq).1) (hP o j)
  obtain ⟨Z,hZo,hZ,hEq⟩ := hCells O I h g k l T G hO hI hh hg hT hC hD hRT h0 g0 NO NI hTo hFrom hRev
    W₀ Z₀ hW₀ hZ₀ i o j u pt.1 w hm1 hm2 hm3 hm4 N hN hNu V W hV.1 hV.2
    (hR.1.2.1 b a).1 (hR.1.2.1 b a).2.1 inter_subset_left inter_subset_right (hGuardSub a b)
    (fun q hq => (hGuard a b q hq).2) hqW hScale (P o j) hP' (hDiag o j)
  have hz : pt ∈ h1SymbolCone Z := ⟨hZ,(hPair.2.2.2.2.1 _ hpt).1⟩
  have eq := hEq d v (mod_analytic_mono hv hN hNW) n pt hz
  simpa only [F,H,U,hAct 0 b,hTau 0 b a] using eq


private theorem build_fixed_counit_normalization
    (hDouble : T_h_4c2c_fixed_roundtrip_actual_operator_doubles_v1)
    (hPhys : T_h_4c2c_fixed_roundtrip_normalized_physicality_v1)
    (hSat : T_h_4c2c_saturated_identity_phase_parents_v1)
    (hCtn : T_h_4a_closed_star_and_contracts_v1)
    (hRec : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ν : Type} (R : IndependentOperatorTuple ν)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (K : ν → ν → F1ZSym → F1ZSym) (T : ν → ν → ν → ν → F1ZSym)
    (M : ν → ν → OpModSec → OpModSec) (U : ν → ν → F1ZSym)
    (hR : IsIndependentOperatorObjectV2 Lam R)
    (hK : h4c2cIsQuantizedOperatorArrow R R rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine R)) 1 K)
    (hT : h4c2cHasOperatorOverlapUnits R R (idCalibratedAffineHom (opToCalibratedAffine R)) K T)
    (h2 : ∀ a b, R.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b})
    (h3 : ∀ a b c, R.O3Op a b c = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b ∩ R.OY a c})
    (h4 : ∀ a b c d, R.O4Op a b c d = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b ∩ R.OY a c ∩ R.OY a d})
    (hU : ∀ a b, g5IsNormalizedUnitary (R.OOp b a) (U a b) ∧
      ∀ D W, IsOpen D → f1IsConic D → D ⊆ R.UOp a → IsOpen W → f1IsConic W → W ⊆ R.OOp b a →
        MapsTo (f1ContactSymplect (R.phiY b a) (R.cY b a)) W D →
        ∀ m A, f1ZIsAnalytic m D A → f1ZEqOn W (K a b A) (g5Ad (U a b) m (R.phiOp b a A)))
    (hM : ∀ a b W_src W_tgt,
      OpCompModPair R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModEqOn W_tgt (M a b v) (R.modAct 0 b (U a b) (R.tauMod 0 b a v))) :
    let C := opToCalibratedAffine R
    let e := idCalibratedAffineHom C
    let c : OpPhysicalComparison ν ν := ⟨e,1,K,T,M⟩
    IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
    IsOpPhysicalComparisonV2 R R rho E phi psi c ∧
    OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) c U := by
  intro C e c
  obtain ⟨hIdDtgt,_,_,hS3,hS4⟩ := hSat R hR h2 h3 h4
  have hId := hCtn.2.2.2.2.1 Lam ν R rho E phi psi 1 hR hK.1 h2 hS3 hS4
  have hB := hDouble R hR K T U hK hT hId hU hIdDtgt h3
  have hCal : IsCalibratedAffineObject Lam C := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSelf := hRec.2.1.1 Lam ν C hCal
  have hPhys' := hPhys R K T M U hR hK hT hId h2 (fun a b => (hIdDtgt a b).1) (fun a b => (hU a b).1)
    (fun a b D W hDo hDc hDa hWo hWc hWdt hMap m A hA => by
      have hW : W ⊆ R.OOp b a := hWdt.trans (hIdDtgt a b).1.subset
      apply (hU a b).2 D W hDo hDc hDa hWo hWc hW _ m A hA
      intro q hq
      have he : opCompPhaseMap R e a b q = f1ContactSymplect (R.phiY b a) (R.cY b a) q := (hIdDtgt a b).2 (hW hq)
      change f1ContactSymplect (R.phiY b a) (R.cY b a) q ∈ D
      rw [← he]
      exact hMap hq) hM hB
  refine ⟨hId,hPhys',⟨(hRec.2.2.2 Lam ν ν C C hCal hCal).1 e hSelf,rfl⟩,fun a b => R.OOp b a,?_,?_,?_,?_⟩
  · intro a b
    have he : opCompDtgt R R e a b = R.OOp b a := (hIdDtgt a b).1
    exact ⟨(hR.1.2.1 b a).1,(hR.1.2.1 b a).2.1,fun q hq => ⟨he.symm ▸ hq,he.symm ▸ hq⟩,fun _ _ => rfl⟩
  · intro a b s t z s' t' z' u hu p p' hp hp' _ _ _ _ hm _
    have hEq : AtlasSame R.OY R.phiY p p' := by
      obtain ⟨v,hv,_,hvv⟩ := hm
      exact ar_atlasSame_trans hCal.1.1 hv hvv
    have h := ar_atlasSame_trans hCal.1.1
      (ar_atlasSame_symm hCal.1.1 (show AtlasSame R.OY R.phiY p' (b,atlasCoord R.phiY p' b) from ⟨hp',rfl⟩))
      (ar_atlasSame_trans hCal.1.1 (ar_atlasSame_symm hCal.1.1 hEq)
        (show AtlasSame R.OY R.phiY p (a,atlasCoord R.phiY p a) from ⟨hp,rfl⟩))
    change f1ContactToPhase (atlasCoord R.phiY p' b) u ∈ R.OOp b a
    rw [h2 b a]
    exact ⟨hu,by rw [h4c2_f1PhaseToContact_contactToPhase_overlap _ hu]; exact h.1⟩
  · intro a b D W
    refine ⟨(hU a b).1.1,(hU a b).1.2.1,(hU a b).1.2.2.1,(hU a b).1.2.2.2,?_,?_⟩
    · intro V_src V_tgt hVs hVsc hVsub hVt hVtc hVtSub hMap _ m A hA
      apply (hU a b).2 V_src V_tgt hVs hVsc hVsub hVt hVtc hVtSub _ m A hA
      intro q hq
      have he : opCompPhaseMap R e a b q = f1ContactSymplect (R.phiY b a) (R.cY b a) q := (hIdDtgt a b).2 (hVtSub hq)
      change f1ContactSymplect (R.phiY b a) (R.cY b a) q ∈ V_src
      rw [← he]
      exact hMap hq
    · intro U_src U_tgt hPair _ _ d v hv
      exact hM a b U_src U_tgt hPair d v hv
  · intro a a' b b' W n q hq
    exact hB a a' b b' n q hq.1.1


theorem S_h_4c2c_fixed_roundtrip_same_paired_physical_counit_v1_v1
    (hCounit : T_h_4c2c_fixed_roundtrip_counit_on_designated_pairs_v1)
    (hBoth : T_h_4c2c_fixed_roundtrip_same_paired_operators_v1)
    (hCells : T_h_4c2c_fixed_roundtrip_actual_rooted_module_cell_v1)
    (hWhole : T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1)
    (hMark : T_h_4c2c_fixed_roundtrip_marked_phase_points_v1)
    (hGeo : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    (hDouble : T_h_4c2c_fixed_roundtrip_actual_operator_doubles_v1)
    (hPhys : T_h_4c2c_fixed_roundtrip_normalized_physicality_v1)
    (hSat : T_h_4c2c_saturated_identity_phase_parents_v1)
    (hCtn : T_h_4a_closed_star_and_contracts_v1)
    (hRec : T_5_7_affine_recognition_v1)
    (hFinite : T_h_4c2c_all_designated_physical_hom_parents_v1)
    (hLocal : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    : T_h_4c2c_fixed_roundtrip_same_paired_physical_counit_v1 := by
  intro Lam m n α β _ _ O I rho E phi psi h g k l T G C D hO hI hh hg hT hG hCalh hCalg hRT hRT' h0 g0
    rs rt NO NI NI' NO' hNO hNI hTo hFrom F H
  obtain ⟨W₀,Z₀,hW₀,hZ₀,hDiag0⟩ := hCounit O I h g k l hO hI hh hg hT hG hCalh hCalg hRT hRT'
    h0 g0 NO NI hNO hNI hTo hFrom
  choose U₁ U₂ P Q hDiag using hDiag0
  let Φ := opCompPhaseMap O h
  let Ψ := fun c b => opCompPhaseMap I g c b
  let A := fun b c => h4RoundtripPhaseSideV1 O I h g W₀ b c
  let B := fun b c => h4RoundtripPhaseSideV1 I O g h Z₀ c b
  let X := fun b c => A b c ∩ Ψ c b ⁻¹' B b c
  let Y := fun b c => B b c ∩ Φ b c ⁻¹' A b c
  have hWinding : ∀ b c, IsOpen (X b c) ∧ f1IsConic (X b c) ∧ X b c ⊆ opCompDtgt I O g c b ∧
        IsOpen (Y b c) ∧ f1IsConic (Y b c) ∧ Y b c ⊆ opCompDtgt O I h b c ∧
        MapsTo (Ψ c b) (X b c) (Y b c) ∧ MapsTo (Φ b c) (Y b c) (X b c) ∧
        (∀ q ∈ X b c, Φ b c (Ψ c b q) = q) ∧ (∀ q ∈ Y b c, Ψ c b (Φ b c q) = q) ∧
        h4IsRoundtripUnitOnV1 (X b c) (l c b ∘ k b c) (P b c) ∧
        h4IsRoundtripUnitOnV1 (Y b c) (k b c ∘ l c b) (Q b c) := by
    intro b c
    obtain ⟨hX,hY,hRest⟩ := hDiag b c
    change U₁ b c = X b c at hX
    change U₂ b c = Y b c at hY
    rw [hX,hY] at hRest
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_⟩ := hRest
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  obtain ⟨p,R,S,outer,mid,hR,hS,hRefR,hRefS,hSafeR,hSafeS,hMaps,hPatch,hPhi,hAssoc,hAct,hTau,
    hTwo,hThree,hFour,hRG,hSG,hKR,hKS,hTR,hTS,hUR,hUS⟩ :=
    hBoth T G P Q hO hI hh hg hT hG hCalh hCalg hRT hRT' h0 g0 W₀ Z₀ hW₀ hZ₀ hWinding
  obtain ⟨TR,hTR⟩ := hTR
  obtain ⟨TS,hTS⟩ := hTS
  let KR := fun a b q => l (mid b) (outer b) (k (outer a) (mid b) q)
  let KS := fun a b q => k (outer b) (mid b) (l (mid a) (outer b) q)
  let MR := fun a b v => H (mid b) (outer b) (F (outer a) (mid b) v)
  let MS := fun a b v => F (outer b) (mid b) (H (mid a) (outer b) v)
  let UR := fun a b => f1ZProd 0 0
    (l (mid b) (outer b) (f1ZProd 0 0 (f1ZAdjoint 0 (I.COp (mid b) (mid b) (mid b)))
      (f1ZAdjoint 0 (T (outer b) (outer a) (mid b) (mid b))))) (P (outer b) (mid b))
  let US := fun a b => f1ZProd 0 0
    (k (outer b) (mid b) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp (outer b) (outer b) (outer b)))
      (f1ZAdjoint 0 (G (mid b) (mid a) (outer b) (outer b))))) (Q (outer b) (mid b))
  let eR := idCalibratedAffineHom (opToCalibratedAffine R)
  let eS := idCalibratedAffineHom (opToCalibratedAffine S)
  let cR : OpPhysicalComparison (Fin p) (Fin p) := ⟨eR,1,KR,TR,MR⟩
  let cS : OpPhysicalComparison (Fin p) (Fin p) := ⟨eS,1,KS,TS,MS⟩
  have hRev := physical_pairs_of_same_quantizer hFinite hLocal hI hO hg hG g0
  have hFwd := physical_pairs_of_same_quantizer hFinite hLocal hO hI hh hT h0
  have hDR b c := (hDiag b c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDS b c := (hDiag b c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hMR := rooted_module_on_same_refined_cells hCells hWhole hMark hGeo O I R S outer mid h g k l T G P
    hO hI hR hRefR hh hg hT hCalh hCalg hRT hRT' h0 g0 NO NI hTo hFrom hRev W₀ Z₀ hW₀ hZ₀ hDR
    (fun a b => (hTwo a b).1) (fun a b => (hTwo a b).2.2.2.2.1) hSafeS
    (fun a q hq => ((hMaps a).1 hq).2) hRG
    (fun a b q hq => (hWinding (outer b) (mid b)).2.2.1 (hRG a b q hq).1)
    (fun b c => (hWinding b c).2.2.2.2.2.2.2.2.2.2.1.1)
    (fun x a => (hAct x a).1) (fun x a b => (hTau x a b).1)
  have hMS := rooted_module_on_same_refined_cells hCells hWhole hMark hGeo I O S R mid outer g h l k G T (fun c b => Q b c)
    hI hO hS hRefS hg hh hG hCalg hCalh hRT' hRT g0 h0 NI NO hFrom hTo hFwd Z₀ W₀ hZ₀ hW₀ (fun c b => hDS b c)
    (fun a b => (hTwo a b).2.1) (fun a b => (hTwo a b).2.2.2.2.2) hSafeR
    (fun a q hq => ((hMaps a).2 hq).2) hSG
    (fun a b q hq => (hWinding (outer b) (mid b)).2.2.2.2.2.1 (hSG a b q hq).1)
    (fun c b => (hWinding b c).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun x a => (hAct x a).2) (fun x a b => (hTau x a b).2)
  have hNR := build_fixed_counit_normalization hDouble hPhys hSat hCtn hRec R KR TR MR UR hR hKR hTR
    (fun a b => (hTwo a b).1) (fun a b c => (hThree a b c).1) (fun a b c d => (hFour a b c d).1) hUR hMR
  have hNS := build_fixed_counit_normalization hDouble hPhys hSat hCtn hRec S KS TS MS US hS hKS hTS
    (fun a b => (hTwo a b).2.1) (fun a b c => (hThree a b c).2) (fun a b c d => (hFour a b c d).2) hUS hMS
  exact ⟨p,R,S,outer,mid,hRefR,hRefS,hR,hS,W₀,Z₀,hW₀,hZ₀,P,Q,UR,US,TR,TS,
    (fun b c => (hWinding b c).2.2.2.2.2.2.2.2.2.2),hKR,hKS,hTR,hTS,hNR.1,hNS.1,hNR.2.1,hNS.2.1,hNR.2.2,hNS.2.2,fun _ _ => rfl,fun _ _ => rfl⟩


end ProjectiveTwistorEinsteinGerms.Cards

end
