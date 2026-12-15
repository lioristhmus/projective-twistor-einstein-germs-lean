module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_marked_phase_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_affine_roundtrip_in_chosen_charts_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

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

private theorem h4c2_f1PhaseToContact_contactToPhase_roundtrip (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem inverse_chart_from_forward {ι κ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hAtC : IsHoloAtlas 5 C.U C.O C.phi)
    (hh : IsCalibratedAffineComparison C D h)
    {i : ι} {j : κ} {x y : P9Pt}
    (hx : x ∈ h.Vsrc i) (hy : y ∈ h.Vtgt j)
    (hF : AtlasSame D.O D.phi (h.f (i,x)) (j,y)) :
    AtlasSame C.O C.phi (h.fInv (j,y)) (i,x) := by
  obtain ⟨_,_,_,hV,hW,_,hBack,hFwd,_⟩ := hh
  have hX : AtlasSame C.O C.phi (i,x) (i,x) := ar_atlasSame_refl hAtC ((hV.1 i).2 hx)
  obtain ⟨p,hp,hpV,hpF⟩ := hFwd (i,x) (j,y) ⟨(i,x),hX,hx,hF⟩
  exact ar_atlasSame_trans hAtC (hBack.1 (j,y) p hy hpV hp) hpF

private theorem f1Phase_zero_coordinate (y : P9Pt) (c : ℂ) : (f1ContactToPhase y c).2 0 = c := rfl

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem h4c2_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    ar_atlasSame_trans hAt1 (ar_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    ar_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same hAt2 (ar_atlasSame_symm hAt2 hsame2) hj


private theorem atlas_representative_near_marked {ι : Type}
    {O : IndependentOperatorTuple ι} {W : ι → Set P9Pt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hW : IsAtlasNbhd O.UY O.OY O.phiY W {p | ∃ a b z, p = O.Q 0 a b z})
    {i : ι} {a b : Bool} {z : ℂ × ℂ}
    (hi : AtlasInChart O.OY (O.Q 0 a b z) i) :
    AtlasIn O.OY O.phiY W (i, atlasCoord O.phiY (O.Q 0 a b z) i) := by
  obtain ⟨p,hp,hWp⟩ := hW.2 (O.Q 0 a b z) ⟨a,b,z,rfl⟩
  exact ⟨p,ar_atlasSame_trans hAt (ar_atlasSame_symm hAt ⟨hi,rfl⟩) hp,hWp⟩

private theorem op_parent_contains_marked {ι : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {i : ι} {a b : Bool} {z : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hi : AtlasInChart O.OY (O.Q 0 a b z) i) :
    f1ContactToPhase (atlasCoord O.phiY (O.Q 0 a b z) i) t ∈ O.UOp i := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨W,hW,_,hCover⟩,_⟩ := hO
  exact (hCover 0 (mem_of_mem_nhds hW) a b z t ht).1 i hi

theorem S_h_4c2c_fixed_roundtrip_marked_phase_points_v1_v1
    (hChart : T_h_4c2c_affine_roundtrip_in_chosen_charts_v1) :
    T_h_4c2c_fixed_roundtrip_marked_phase_points_v1 := by
  intro ι κ Lam O1 O2 rho E phi psi h g k l C D hO1 hO2 hQh hQg hh hg hComp h0 g0
    W Z hW hZ i j u v p_s p_t x y hu hv hi hj hm
  have hCal1 : IsCalibratedAffineObject Lam C := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCal2 : IsCalibratedAffineObject Lam D := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt1 := hCal1.1.1
  have hAt2 := hCal2.1.1
  have hx : x ∈ h.Vsrc i := hQh.2.1 _ _ _ _ hi
  have hy : y ∈ h.Vtgt j := by
    have hC := hQh.2.2.1 (O2.modPatch j).1 (O2.modPatch j).2 v j
    rw [h0] at hC
    exact hC hj
  have hys : y ∈ g.Vsrc j := hQg.2.1 _ _ _ _ hj
  have hxt : x ∈ g.Vtgt i := by
    have hC := hQg.2.2.1 (O1.modPatch i).1 (O1.modPatch i).2 u i
    rw [g0] at hC
    exact hC hi
  obtain ⟨hYchart,hYcoord⟩ := h4c2_atlasMapsTo_coord hAt1 hAt2 hh.2.2.2.2.2.1 hi hx hj hm
  have hYcoord : atlasCoord O2.phiY (h.f (i,x)) j = y := hYcoord
  have hF : AtlasSame O2.OY O2.phiY (h.f (i,x)) (j,y) := ⟨hYchart,hYcoord⟩
  obtain ⟨W',hW',hR⟩ := hChart C D h g hCal1 hCal2 hh hg hComp
  have hxW := atlas_representative_near_marked hAt1 hW hi
  have hyZ := atlas_representative_near_marked hAt2 hZ hj
  have hxW' := atlas_representative_near_marked hAt1 hW' hi
  obtain ⟨hG,hProd,hShift⟩ := hR i j x hxW' hx hYchart (hYcoord.symm ▸ hys)
  change AtlasSame O1.OY O1.phiY (g.f (j,atlasCoord O2.phiY (h.f (i,x)) j)) (i,x) at hG
  change g.unit j i (atlasCoord O2.phiY (h.f (i,x)) j) * h.unit i j x = 1 at hProd
  change (g.unit j i (atlasCoord O2.phiY (h.f (i,x)) j))⁻¹ * h.shift i j x +
    g.shift j i (atlasCoord O2.phiY (h.f (i,x)) j) = 0 at hShift
  rw [hYcoord] at hG hProd hShift
  have hn := (hh.2.2.2.2.2.2.2.2.2.2.1 i x j hx hYchart).1
  have hn' : g.unit j i y = (h.unit i j x)⁻¹ := by
    calc
      _ = (g.unit j i y * h.unit i j x) * (h.unit i j x)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
      _ = _ := by rw [hProd,one_mul]
  have hBack : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY g.Vsrc g.f p_t p_s :=
    ⟨(j,y),⟨hj,rfl⟩,hys,ar_atlasSame_trans hAt1 hG (ar_atlasSame_symm hAt1 ⟨hi,rfl⟩)⟩
  have hΦback := inverse_chart_from_forward hAt1 hh hx hy hF
  have hΨback := inverse_chart_from_forward hAt2 hg hys hxt hG
  have hGcoord : atlasCoord O1.phiY (g.f (j,y)) i = x := hG.2
  have hPhiCoord : atlasCoord O1.phiY (h.fInv (j,y)) i = x := hΦback.2
  have hPsiCoord : atlasCoord O2.phiY (g.fInv (i,x)) j = y := hΨback.2
  have hqS (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase x t ∈ O1.UOp i :=
    op_parent_contains_marked hO1 ht hi
  have hqT (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase y t ∈ O2.UOp j :=
    op_parent_contains_marked hO2 ht hj
  have hΦ (t : ℂ) (ht : t ≠ 0) :
      opCompPhaseMap O1 h i j (f1ContactToPhase y t) = f1ContactToPhase x (h.unit i j x * t) := by
    simp only [opCompPhaseMap,h4c2_f1PhaseToContact_contactToPhase_roundtrip _ ht,
      hPhiCoord,f1Phase_zero_coordinate]
  have hΨ (t : ℂ) (ht : t ≠ 0) :
      opCompPhaseMap O2 g j i (f1ContactToPhase x t) = f1ContactToPhase y (g.unit j i y * t) := by
    simp only [opCompPhaseMap,h4c2_f1PhaseToContact_contactToPhase_roundtrip _ ht,
      hPsiCoord,f1Phase_zero_coordinate]
  have hDg (t : ℂ) (ht : t ≠ 0) :
      f1ContactToPhase x t ∈ opCompDtgt O2 O1 g j i := by
    refine ⟨hqS t ht,?_,?_,?_⟩
    · simpa only [h4c2_f1PhaseToContact_contactToPhase_roundtrip _ ht] using hxt
    · rw [h4c2_f1PhaseToContact_contactToPhase_roundtrip _ ht]
      exact hΨback.1
    · rw [hΨ t ht,hn']; exact hqT _ (mul_ne_zero (inv_ne_zero hn) ht)
  have hRev : (u,(1 : ℂ)) ∈ h4ModTgtAtV1 O2 O1 g 0 j i := by
    simp only [h4ModTgtAtV1,h4ModTgtPhaseAtV1,h4ModSrcPhaseAtV1,g0,Set.mem_ofPred_eq]
    refine ⟨⟨hu,hi,hDg 1 one_ne_zero⟩,v,⟨hv,hj,hys,hG.1,?_⟩,hBack⟩
    change f1ContactToPhase (atlasCoord O1.phiY (g.f (j,y)) i)
      ((g.unit j i y)⁻¹ * 1) ∈ opCompDtgt O2 O1 g j i
    rw [hGcoord]
    exact hDg ((g.unit j i y)⁻¹ * 1)
      (mul_ne_zero (by rw [hn',inv_inv]; exact hn) one_ne_zero)
  refine ⟨hBack,hn,hProd,hShift,hRev,?_⟩
  intro t ht qs qt A B Φ Ψ
  let s := (h.unit i j x)⁻¹ * t
  have hs : s ≠ 0 := mul_ne_zero (inv_ne_zero hn) ht
  have hsx : h.unit i j x * s = t := by simp only [s,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hPhi : Φ qt = qs := (hΦ s hs).trans (congrArg (f1ContactToPhase x) hsx)
  have hPsi : Ψ qs = qt := by simpa only [Ψ,qs,qt,s,hn'] using hΨ t ht
  have hA : qs ∈ A := by
    change f1ContactToPhase x t ∈ h4RoundtripPhaseSideV1 O1 O2 h g W i j
    simpa only [h4RoundtripPhaseSideV1,Set.mem_ofPred_eq,
      h4c2_f1PhaseToContact_contactToPhase_roundtrip _ ht,f1Phase_zero_coordinate,hYcoord] using
        (show f1ContactToPhase x t ∈ O1.UOp i ∧ AtlasIn O1.OY O1.phiY W (i,x) ∧
          x ∈ h.Vsrc i ∧ x ∈ g.Vtgt i ∧ AtlasInChart O2.OY (h.f (i,x)) j ∧
          y ∈ h.Vtgt j ∧ y ∈ g.Vsrc j ∧ f1ContactToPhase y s ∈ O2.UOp j from
          ⟨hqS t ht,hxW,hx,hxt,hYchart,hy,hys,hqT s hs⟩)
  have hB : qt ∈ B := by
    change f1ContactToPhase y s ∈ h4RoundtripPhaseSideV1 O2 O1 g h Z j i
    have hz : (g.unit j i y)⁻¹ * s = t := by rw [hn',inv_inv,hsx]
    simpa only [h4RoundtripPhaseSideV1,Set.mem_ofPred_eq,
      h4c2_f1PhaseToContact_contactToPhase_roundtrip _ hs,f1Phase_zero_coordinate,hGcoord,hz] using
        (show f1ContactToPhase y s ∈ O2.UOp j ∧ AtlasIn O2.OY O2.phiY Z (j,y) ∧
          y ∈ g.Vsrc j ∧ y ∈ h.Vtgt j ∧ AtlasInChart O1.OY (g.f (j,y)) i ∧
          x ∈ g.Vtgt i ∧ x ∈ h.Vsrc i ∧ f1ContactToPhase x t ∈ O1.UOp i from
          ⟨hqT s hs,hyZ,hys,hy,hG.1,hxt,hx,hqS t ht⟩)
  refine ⟨⟨hA,?_⟩,⟨hB,?_⟩,hPhi,hPsi⟩
  · change Ψ qs ∈ B
    rw [hPsi]
    exact hB
  · change Φ qt ∈ A
    rw [hPhi]
    exact hA

end ProjectiveTwistorEinsteinGerms.Cards

end
