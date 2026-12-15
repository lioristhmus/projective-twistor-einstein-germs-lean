module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_comparison_pair_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_affine_roundtrip_in_chosen_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_roundtrip_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_actual_fixed_physical_parent_with_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/- Use only the sky clauses of a rooted physical comparison for the
pointwise roundtrip. The two saturation clauses for quantizers on
an entire chart are not hypotheses on the given leg. -/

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

private def skyGuard {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ) : Prop :=
  (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
    atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i) ∧
  (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
    atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j)

private theorem marked (hChart : T_h_4c2c_affine_roundtrip_in_chosen_charts_v1) :
  ∀ {ι κ : Type} {Lam : ℂ} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι),
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    skyGuard O1 O2 h →
    skyGuard O2 O1 g →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    h.base 0 = 0 → g.base 0 = 0 →
    ∀ (W : ι → Set P9Pt) (Z : κ → Set P9Pt),
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} →
      IsAtlasNbhd D.U D.O D.phi Z {p | ∃ a b z, p = D.Q 0 a b z} →
      ∀ i j (u v : ℂ × ℂ),
        let Ps := O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 u
        let Pt := O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 v
        let x := atlasCoord O1.phiY Ps i
        let y := atlasCoord O2.phiY Pt j
        (u,(1 : ℂ)) ∈ O1.modDom 0 i → (v,(1 : ℂ)) ∈ O2.modDom 0 j →
        AtlasInChart O1.OY Ps i → AtlasInChart O2.OY Pt j →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f Ps Pt →
        AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY g.Vsrc g.f Pt Ps ∧
        h.unit i j x ≠ 0 ∧ g.unit j i y * h.unit i j x = 1 ∧
        (g.unit j i y)⁻¹ * h.shift i j x + g.shift j i y = 0 ∧
        (u,(1 : ℂ)) ∈ h4ModTgtAtV1 O2 O1 g 0 j i ∧
        ∀ t : ℂ, t ≠ 0 →
          let qs := f1ContactToPhase x t
          let qt := f1ContactToPhase y ((h.unit i j x)⁻¹ * t)
          let A := h4RoundtripPhaseSideV1 O1 O2 h g W i j
          let B := h4RoundtripPhaseSideV1 O2 O1 g h Z j i
          let Φ := opCompPhaseMap O1 h i j
          let Ψ := opCompPhaseMap O2 g j i
          qs ∈ A ∩ Ψ ⁻¹' B ∧ qt ∈ B ∩ Φ ⁻¹' A ∧ Φ qt = qs ∧ Ψ qs = qt := by
  intro ι κ Lam O1 O2 h g C D hO1 hO2 hQh hQg hh hg hComp h0 g0
    W Z hW hZ i j u v p_s p_t x y hu hv hi hj hm
  have hCal1 : IsCalibratedAffineObject Lam C := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCal2 : IsCalibratedAffineObject Lam D := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt1 := hCal1.1.1
  have hAt2 := hCal2.1.1
  have hx : x ∈ h.Vsrc i := hQh.1 _ _ _ _ hi
  have hy : y ∈ h.Vtgt j := by
    have hC := hQh.2 (O2.modPatch j).1 (O2.modPatch j).2 v j
    rw [h0] at hC
    exact hC hj
  have hys : y ∈ g.Vsrc j := hQg.1 _ _ _ _ hj
  have hxt : x ∈ g.Vtgt i := by
    have hC := hQg.2 (O1.modPatch i).1 (O1.modPatch i).2 u i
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
private lemma h4c2_f1PhaseToContact_smul_roundtrip (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4c2_continuousOn_f1PhaseToContact_roundtrip :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private theorem open_atlas_inside {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    (W : ι → Set P9Pt) (hW : ∀ i, IsOpen (W i)) (i : ι) :
    IsOpen {x : P9Pt | AtlasIn O φ W (i,x)} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨⟨j,y⟩,hS,hy⟩ := hx
  have hD := (hAt.2.2.2.1 i j).differentiableAt ((hAt.2.1 i j).1.mem_nhds hS.1)
  have hEq : φ i j x = y := hS.2
  have hY : φ i j x ∈ W j := hEq.symm ▸ hy
  filter_upwards [(hAt.2.1 i j).1.mem_nhds hS.1,
    hD.continuousAt.tendsto.eventually ((hW j).mem_nhds hY)] with v hv hV
  exact ⟨(j,φ i j v),⟨hv,rfl⟩,hV⟩

private lemma h3d199_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) := by
  have hC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
    continuous_pi fun k => by fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  exact (hV.preimage hC).inter (isOpen_ne.preimage continuous_snd)

private lemma h3d199_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  ext i; fin_cases i <;> rfl

private lemma h3d199_cone_scale {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧
      ∀ u : ℂ, u ≠ 0 → (pt.1,u * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2,fun _ hu => ⟨hpt.1,mul_ne_zero hu hpt.2⟩⟩

private theorem chosen_module_at_mark {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hMod,_⟩ := hO
  obtain ⟨W,hW,_,hStd,_⟩ := hMod
  exact hStd 0 (mem_of_mem_nhds hW)

private theorem covered_by_guarded_module_charts
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {U : ι → Set P9Pt}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hGuard : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ U i) :
    h4c2c_chartsCoverSky O x id U := by
  intro a b z
  obtain ⟨i,ha,hb,hi⟩ := hStd.2.2.2.1 a b z
  exact ⟨i,ha,hb,hi,hGuard _ _ _ _ hi⟩

private theorem actualModule
    (parent : T_j_6e_h3d_actual_fixed_physical_parent_with_graph_v1)
    (localData : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    {ι κ α β : Type} [Fintype α] [Fintype β] {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {c : OpPhysicalComparison ι κ}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ O.modDom 0 i))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => I)
      (fun _ => c.affHom.base 0) (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ I.modDom 0 i))
    (h0 : c.affHom.base 0 = 0)
    (hO : IsIndependentOperatorObjectV2 Λ O) (hI : IsIndependentOperatorObjectV2 Λ I)
    (hc : IsRootedOpPhysicalComparisonV1 O I 1 (fun _ => 1) id id c Cs Ct)
    (marks : ∀ R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct,
      h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod)
    (i : ι) (j : κ) (u v : ℂ × ℂ)
    (hu : (u,1) ∈ O.modDom 0 i) (hv : (v,1) ∈ I.modDom 0 j)
    (htgt : (v,1) ∈ h4ModTgtAtV1 O I c.affHom 0 i j)
    (hm : AtlasMapsTo O.OY O.phiY I.OY I.phiY c.affHom.Vsrc c.affHom.f
      (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u)
      (I.Q 0 (I.modPatch j).1 (I.modPatch j).2 v)) :
    h912ActualModuleArrowV1 O I c Cs Ct i j u v := by
  obtain ⟨phys,std,hSrc,hTgt,hk,_⟩ := hc
  have ⟨hAn,_,_,_,_,_,_,_,_,_,_,_,_,hGraph⟩ := phys
  have locI : h4HasLocalSkyModuleDataV1 I (c.affHom.base 0) :=
    h0.symm ▸ (localData.1 I hI).self_of_nhds
  obtain ⟨P,hi,hj,he,_,graph⟩ := parent O I c.affHom c.spin c.kOp hO hI phys hk
    hAn.continuousAt hGraph (localData.1 O hO).self_of_nhds locI
    (covered_by_guarded_module_charts (chosen_module_at_mark hO) hSrc)
    (covered_by_guarded_module_charts std (fun a b z l e => (hTgt a b z l e).1)) i j v htgt
  subst i
  subst j
  let q := (![v.1,v.2] : H3ModQ)
  have hq : q ∈ P.target := by
    change q ∈ Metric.ball ![P.center.1,P.center.2] P.radius
    rw [he]
    exact Metric.mem_ball_self P.spec.1
  have hang : P.angle q = ![u.1,u.2] := by
    apply graph q ![u.1,u.2] (Metric.mem_ball_self P.spec.1)
    rw [h0]
    exact hm
  obtain ⟨s,hs,hXs,hus⟩ := Cs.cover 0 P.i ![u.1,u.2] hu
  obtain ⟨t,ht,hXt,hvt⟩ := Ct.cover (c.affHom.base 0) P.j q hv
  have hB : IsOpen (P.target ∩ P.angle ⁻¹' Cs.V s) :=
    P.spec.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (Cs.open_angle s)
  have hqs : P.angle q ∈ Cs.V s := hang.symm ▸ hus
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((hB.inter (Ct.open_angle t)).mem_nhds (show q ∈ _ from ⟨⟨hq,hqs⟩,hvt⟩))
  let R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct :=
    ⟨P,s,t,hs,ht,hXs,hXt,q,r,hr,fun _ h => (hball h).1.1,fun _ h => (hball h).2,
      fun _ h => (hball h).1.2⟩
  let Vb := R.window
  have hVbo : IsOpen Vb := Metric.isOpen_ball
  have hVbP : Vb ⊆ P.target := R.in_parent
  let Vsb := P.source ∩ P.angleInv ⁻¹' Vb
  have hVso : IsOpen Vsb :=
    P.spec.2.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage P.spec.2.1 hVbo
  have hSt : Set.MapsTo P.angleInv Vsb Vb := fun _ h => h.2
  have hTs : Set.MapsTo P.angle Vb Vsb := by
    intro z hz
    have e := P.spec.2.2.2.2.2.2.2.1 z (hVbP hz)
    exact ⟨e.1,by change P.angleInv (P.angle z) ∈ Vb; rw [e.2.1]; exact hz⟩
  have hSsub : Vsb ⊆ P.source ∩ Cs.V s := by
    intro z hz
    have e := (P.spec.2.2.2.2.2.2.2.2.1 z hz.1).2
    have hz' : P.angle (P.angleInv z) ∈ Cs.V s := R.in_source (hSt hz)
    exact ⟨hz.1,e ▸ hz'⟩
  have hqb : q ∈ Vb := Metric.mem_ball_self hr
  refine ⟨R,rfl,rfl,rfl,hang,marks R,Vsb,Vb,hVso,hVbo,hang ▸ hTs hqb,hqb,hSsub,
    Set.Subset.rfl,hTs,hSt,?_⟩
  have hSrc : h1SymbolCone Vsb ⊆ opCompModDsrcV2 O I c.affHom P.i P.j :=
    fun p hp => P.spec.2.2.2.1 ⟨hp.1.1,hp.2⟩
  have hTgt : h1SymbolCone Vb ⊆ opCompModDtgtV2 O I c.affHom P.i P.j :=
    fun p hp => P.spec.2.2.2.2.1 ⟨hVbP hp.1,hp.2⟩
  have hOldPair : OpCompModPair O I c.affHom P.i P.j (h1SymbolCone Vsb) (h1SymbolCone Vb) := by
    refine ⟨h3d199_cone_open hVso,h3d199_cone_scale,hSrc,h3d199_cone_open hVbo,h3d199_cone_scale,hTgt,?_⟩
    intro p hp
    let q := (![p.1.1,p.1.2] : H3ModQ)
    exact ⟨(P.angle q 0,P.angle q 1),⟨by rw [h3d199_eta]; exact hTs hp.1,hp.2⟩,
      (P.spec.2.2.2.2.2.2.2.1 q (hVbP hp.1)).2.2⟩
  have hOldBi : OpCompModBiPair O I c.affHom P.i P.j (h1SymbolCone Vsb) (h1SymbolCone Vb) := by
    refine ⟨hOldPair,?_⟩
    intro p hp
    let q := (![p.1.1,p.1.2] : H3ModQ)
    let w := P.angleInv q
    have hw : w ∈ Vb := hSt hp.1
    have he := (P.spec.2.2.2.2.2.2.2.2.1 q hp.1.1).2
    refine ⟨(w 0,w 1),⟨by rw [h3d199_eta]; exact hw,hp.2⟩,?_⟩
    have hed := (P.spec.2.2.2.2.2.2.2.1 w (hVbP hw)).2.2
    simpa [w,he,q] using hed
  exact hOldBi

/- The neighbourhoods specifying the leg units may be different from the
neighbourhoods supplied by the affine germ identities. Restrict in both
directions and keep the two actual contact charts. -/
private lemma cutSide {ι κ : Type} {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {W W₀ : ι → Set P9Pt} {i : ι} {j : κ}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hW : IsAtlasNbhd O.UY O.OY O.phiY W {p | ∃ a b z, p = O.Q 0 a b z})
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U)
    (hU : U ⊆ h4RoundtripPhaseSideV1 O I h g W₀ i j) :
    IsOpen (U ∩ h4RoundtripPhaseSideV1 O I h g W i j) ∧
    f1IsConic (U ∩ h4RoundtripPhaseSideV1 O I h g W i j) := by
  let B := {x : P9Pt | AtlasIn O.OY O.phiY W (i,x)}
  have hCal : IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb : IsOpen B := open_atlas_inside hCal.1.1 W (fun a => (hW.1 a).1) i
  have heq : U ∩ h4RoundtripPhaseSideV1 O I h g W i j = U ∩ f1PhaseToContact ⁻¹' B := by
    ext q
    exact ⟨fun e => ⟨e.1,e.2.2.1⟩, fun e => ⟨e.1,(hU e.1).1,e.2,(hU e.1).2.2⟩⟩
  rw [heq]
  have hsub : U ⊆ f1ConicSector := fun _ e => (hO.2.2.2.2.1 i).1 (hU e).1
  refine ⟨(h4c2_continuousOn_f1PhaseToContact_roundtrip.mono hsub).isOpen_inter_preimage ho hb,?_⟩
  intro q e s hs
  refine ⟨hc q e.1 s hs,?_⟩
  change f1PhaseToContact (q.1,s • q.2) ∈ B
  rw [h4c2_f1PhaseToContact_smul_roundtrip _ hs]
  exact e.2

/-- Match the two physical coordinates before choosing the testing domains.
The local parent comes from the original angular graph, while the slit
comparison is the actual FMod of the leg. -/
theorem S_9_12_actual_comparison_pair_v1_v1
    (hChart : T_h_4c2c_affine_roundtrip_in_chosen_charts_v1)
    (hParents : T_h_4c2c_actual_roundtrip_phase_parents_v1)
    (parent : T_j_6e_h3d_actual_fixed_physical_parent_with_graph_v1)
    (localData : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1) :
    T_9_12_actual_comparison_pair_v1 := by
  intro ι κ α β _ _ Λ O I c d Cs Ct h0 g0 W Z C D h g Ct' Cs'
    hO hI hh hg hr hs hc hd mc md hW hZ i j u v hu hv hm
  have guardH : skyGuard O I h :=
    ⟨hc.2.2.1,fun a b z l e => (hc.2.2.2.1 a b z l e).1⟩
  have guardG : skyGuard I O g :=
    ⟨hd.2.2.1,fun a b z l e => (hd.2.2.2.1 a b z l e).1⟩
  have hi := ((chosen_module_at_mark hO).2.1 i u 1).mp hu
  have hj := ((chosen_module_at_mark hI).2.1 j v 1).mp hv
  obtain ⟨back,hn,prod,shift,htg,pt⟩ := marked hChart O I h g hO hI guardH guardG hh hg hr
    h0 g0 W Z hW hZ i j u v hu hv hi.2 hj.2 hm
  obtain ⟨_,_,_,_,hth,_⟩ := marked hChart I O g h hI hO guardG guardH hg hh hs
    g0 h0 Z W hZ hW j i v u hv hu hj.2 hi.2 back
  refine ⟨?_,actualModule parent localData Cs Ct' h0 hO hI hc mc i j u v hu hv hth hm,
    actualModule parent localData Ct Cs' g0 hI hO hd md j i v u hv hu htg back⟩
  obtain ⟨W₀,Z₀,hW₀,hZ₀,A⟩ := hParents O I h g hO hI hh hg hr hs
  obtain ⟨_,_,_,_,_,pt₀⟩ := marked hChart O I h g hO hI guardH guardG hh hg hr
    h0 g0 W₀ Z₀ hW₀ hZ₀ i j u v hu hv hi.2 hj.2 hm
  obtain ⟨U,V,hU,hV,uO,uC,uD,vO,vC,vD,uCont,vCont,uH,vH,_,_,uInv,vInv⟩ := A i j
  let B := h4RoundtripPhaseSideV1 O I h g W i j
  let E := h4RoundtripPhaseSideV1 I O g h Z j i
  let Φ := opCompPhaseMap O h i j
  let Ψ := opCompPhaseMap I g j i
  let X := U ∩ B
  let Y := V ∩ E
  have uA : U ⊆ h4RoundtripPhaseSideV1 O I h g W₀ i j := by rw [hU]; exact Set.inter_subset_left
  have vA : V ⊆ h4RoundtripPhaseSideV1 I O g h Z₀ j i := by rw [hV]; exact Set.inter_subset_left
  have ⟨xo,xc⟩ := cutSide hO hW uO uC uA
  have ⟨yo,yc⟩ := cutSide hI hZ vO vC vA
  let X' := X ∩ Ψ ⁻¹' Y
  let Y' := Y ∩ Φ ⁻¹' X
  have xsub : X' ⊆ U := fun _ e => e.1.1
  have ysub : Y' ⊆ V := fun _ e => e.1.1
  have xmap : MapsTo Ψ X' Y' := by
    intro q e
    exact ⟨e.2,show Φ (Ψ q) ∈ X by rw [show Φ (Ψ q) = q from uInv q e.1.1]; exact e.1⟩
  have ymap : MapsTo Φ Y' X' := by
    intro q e
    exact ⟨e.2,show Ψ (Φ q) ∈ Y by rw [show Ψ (Φ q) = q from vInv q e.1.1]; exact e.1⟩
  refine ⟨hm,back,hn,prod,shift,X',Y',
    (uCont.mono Set.inter_subset_left).isOpen_inter_preimage xo yo,?_,xsub.trans uD,
    fun _ e => ⟨e.1.2,e.2.2⟩,
    (vCont.mono Set.inter_subset_left).isOpen_inter_preimage yo xo,?_,ysub.trans vD,
    fun _ e => ⟨e.1.2,e.2.2⟩,uCont.mono xsub,vCont.mono ysub,xmap,ymap,
    fun q e => uInv q (xsub e),fun q e => vInv q (ysub e),?_⟩
  · intro q e t ht
    refine ⟨xc q e.1 t ht,?_⟩
    change opCompPhaseMap I g j i (q.1,t • q.2) ∈ Y
    rw [uH q (xsub e) t ht]
    exact yc _ e.2 t ht
  · intro q e t ht
    refine ⟨yc q e.1 t ht,?_⟩
    change opCompPhaseMap O h i j (q.1,t • q.2) ∈ X
    rw [vH q (ysub e) t ht]
    exact xc _ e.2 t ht
  · intro t ht qs qt
    obtain ⟨p,q,hf,hb⟩ := pt t ht
    obtain ⟨p₀,q₀,_,_⟩ := pt₀ t ht
    have hxs : qs ∈ X := ⟨by rw [hU]; exact p₀,p.1⟩
    have hyt : qt ∈ Y := ⟨by rw [hV]; exact q₀,q.1⟩
    change Φ qt = qs at hf
    change Ψ qs = qt at hb
    exact ⟨⟨hxs,show Ψ qs ∈ Y by rw [hb]; exact hyt⟩,
      ⟨hyt,show Φ qt ∈ X by rw [hf]; exact hxs⟩,hf,hb⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
