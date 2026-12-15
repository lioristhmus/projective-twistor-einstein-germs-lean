module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_marked_arrow_full_phase_guards_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {spin : FullSpinGroup.Spin}
    (hh : IsCalibratedAffinePhysicalArrow C D rho E phi psi h spin)
    {i : ι} {j : κ} {x y : P9Pt}
    (hx : x ∈ h.Vsrc i) (hy : y ∈ h.Vtgt j)
    (hF : AtlasSame D.O D.phi (h.f (i,x)) (j,y)) :
    AtlasSame C.O C.phi (h.fInv (j,y)) (i,x) := by
  obtain ⟨_,_,_,_,hV,_,_,hBack,hFwd,_,_,_,_,_⟩ := hh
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


private lemma same_sky_chart_relation {ι : Type} {U : ι → Set P9Pt}
    {A : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U A φ)
    {p : ι × P9Pt} {b i : ι} (hb : AtlasInChart A p b) (hi : AtlasInChart A p i) :
    atlasCoord φ p b ∈ A b i ∧ φ b i (atlasCoord φ p b) = atlasCoord φ p i := by
  have h1 := hAt.2.2.2.2.1 p.1 b hb
  have h2 := hAt.2.2.2.2.2.1 p.1 b p.2 hb
  have hc := hAt.2.2.2.2.2.2.1 b p.1 i (atlasCoord φ p b) h1
    (by dsimp only [atlasCoord]; rw [h2]; exact hi)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

theorem S_h_4c2c_marked_arrow_full_phase_guards_v1_v1
    (hGeo : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1) :
    T_h_4c2c_marked_arrow_full_phase_guards_v1 := by
  intro Lam ι κ O I rho E phi psi h spin k hO hI hArr h0 Φ Δ G
  obtain ⟨hSingle,hDouble⟩ := hGeo hO hI hArr
  have hCalO : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCalI : IsCalibratedAffineObject Lam (opToCalibratedAffine I) :=
    hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtO := hCalO.1.1
  have hAtI := hCalI.1.1
  have hConI := hCalI.1.2.1
  refine ⟨?_,?_⟩
  · intro i i' i'' j j' j''
    let B := (I.O3Op j j' j'' ∩ Δ i i' j j') ∩ Δ i i'' j j''
    have hB : B ⊆ opCompDtgt O I h i j := fun q hq => by
      have hq' := hq.1.2
      change q ∈ opCompDov O I h i i' j j' at hq'
      rw [(hDouble i i' j j').1] at hq'
      exact hq'.1.1.2
    have hBopen : IsOpen B := ((hI.1.2.2.1 j j' j'').1.inter
      (hDouble i i' j j').2.1).inter (hDouble i i'' j j'').2.1
    have hC : ContinuousOn (Φ i j) B := (hSingle i j).2.2.1.mono hB
    refine ⟨hC.isOpen_inter_preimage hBopen (hO.1.2.2.1 i i' i'').1, ?_,?_⟩
    · intro q hq c hc
      refine ⟨⟨⟨(hI.1.2.2.1 j j' j'').2.1 _ hq.1.1.1 c hc,
        (hDouble i i' j j').2.2.1 _ hq.1.1.2 c hc⟩,
        (hDouble i i'' j j'').2.2.1 _ hq.1.2 c hc⟩,?_⟩
      change opCompPhaseMap O h i j (q.1,c • q.2) ∈ O.O3Op i i' i''
      rw [(hSingle i j).2.2.2.1 q (hB hq.1) c hc]
      exact (hO.1.2.2.1 i i' i'').2.1 _ hq.2 c hc
    · intro q hq
      have h1 := hq.1.1.2
      have h2 := hq.1.2
      exact ⟨hq.1.1.1,h1.2.1,h1.2.2.1,h2.2.2.1,h1.2.2.2.1,h1.2.2.2.2.1,
        h2.2.2.2.2.1,hq.2⟩
  · intro s t z s' t' z' p r hMap
    have hh := hArr.1
    have hForward := hh.2.2.2.2.2.2.1
    obtain ⟨W0,hW0,_,hCovO⟩ := hO.2.2.2.2.2.2.2.2.1
    obtain ⟨Z0,hZ0,_,hCovI⟩ := hI.2.2.2.2.2.2.2.2.1
    have hSC := fun u hu => hCovO 0 (mem_of_mem_nhds hW0) s t z u hu
    have hMC := fun u hu => hCovI 0 (mem_of_mem_nhds hZ0) s' t' z' u hu
    let y := fun j => atlasCoord I.phiY r j
    let x := fun i => atlasCoord O.phiY p i
    have hRead : ∀ i j, AtlasInChart O.OY p i → AtlasInChart I.OY r j →
        ∀ u : ℂ, u ≠ 0 →
          f1ContactToPhase (y j) u ∈ opCompDtgt O I h i j ∧
          ∃ v : ℂ, v ≠ 0 ∧ Φ i j (f1ContactToPhase (y j) u) = f1ContactToPhase (x i) v := by
      intro i j hi hj u hu
      have hx : x i ∈ h.Vsrc i := hArr.2.1 _ _ _ _ hi
      have hy : y j ∈ h.Vtgt j := by
        have hh' := hArr.2.2.1 s' t' z' j
        rw [h0] at hh'
        exact hh' hj
      obtain ⟨hyC,hyEq⟩ := h4c2_atlasMapsTo_coord hAtO hAtI hForward hi hx hj hMap
      have hFwd : AtlasSame I.OY I.phiY (h.f (i,x i)) (j,y j) := ⟨hyC,hyEq⟩
      have hInverse := inverse_chart_from_forward hAtO hh hx hy hFwd
      have hUnit := (hh.2.2.2.2.2.2.2.2.2.2.2.1 i (x i) j hx hyC).1
      have hv : h.unit i j (x i) * u ≠ 0 := mul_ne_zero hUnit hu
      have hInverseCoord : atlasCoord O.phiY (h.fInv (j,y j)) i = x i := hInverse.2
      have hPhi : Φ i j (f1ContactToPhase (y j) u) = f1ContactToPhase (x i) (h.unit i j (x i) * u) := by
        simp only [Φ, opCompPhaseMap, h4c2_f1PhaseToContact_contactToPhase_roundtrip _ hu,
          hInverseCoord, f1Phase_zero_coordinate]
      refine ⟨⟨(hMC u hu).1 j hj,?_⟩,_,hv,hPhi⟩
      rw [h4c2_f1PhaseToContact_contactToPhase_roundtrip _ hu]
      refine ⟨hy,hInverse.1,?_⟩
      change Φ i j (f1ContactToPhase (y j) u) ∈ O.UOp i
      rw [hPhi]
      exact (hSC _ hv).1 i hi
    have hPair : ∀ i i' j j', AtlasInChart O.OY p i → AtlasInChart O.OY p i' →
        AtlasInChart I.OY r j → AtlasInChart I.OY r j' →
        ∀ u : ℂ, u ≠ 0 → f1ContactToPhase (y j) u ∈ Δ i i' j j' := by
      intro i i' j j' hi hi' hj hj' u hu
      obtain ⟨hDz,v,hv,hΦ⟩ := hRead i j hi hj u hu
      obtain ⟨hOverlap,hEq⟩ := same_sky_chart_relation hAtI hj hj'
      have hn : I.cY j j' (y j) ≠ 0 := by
        intro hz0
        have hc := hConI.1.2.2 j j' j (y j) hOverlap (hAtI.2.2.2.2.1 _ _ hOverlap)
        change I.cY j' j (I.phiY j j' (y j)) * I.cY j j' (y j) = I.cY j j (y j) at hc
        have hDiag : I.cY j j (y j) = 1 := hConI.1.2.1 j _ ((hAtI.2.1 j j').2 hOverlap)
        rw [hz0,mul_zero,hDiag] at hc
        exact one_ne_zero hc.symm
      have hv' : (I.cY j j' (y j))⁻¹ * u ≠ 0 := mul_ne_zero (inv_ne_zero hn) hu
      have hEq' : I.phiY j j' (y j) = y j' := hEq
      have hDelta : f1ContactSymplect (I.phiY j j') (I.cY j j') (f1ContactToPhase (y j) u)
          = f1ContactToPhase (y j') ((I.cY j j' (y j))⁻¹ * u) := by
        simp only [f1ContactSymplect,h4c2_f1PhaseToContact_contactToPhase_roundtrip _ hu,
          hEq', f1Phase_zero_coordinate]
      change f1ContactToPhase (y j) u ∈ opCompDov O I h i i' j j'
      rw [(hDouble i i' j j').1]
      refine ⟨⟨⟨(hMC u hu).2.1 j j' hj hj',hDz⟩,?_⟩,?_⟩
      · change f1ContactSymplect (I.phiY j j') (I.cY j j') (f1ContactToPhase (y j) u) ∈
          opCompDtgt O I h i' j'
        rw [hDelta]
        exact (hRead i' j' hi' hj' _ hv').1
      · change Φ i j (f1ContactToPhase (y j) u) ∈ O.OOp i i'
        rw [hΦ]
        exact (hSC v hv).2.1 i i' hi hi'
    intro i j hi hj u hu q
    obtain ⟨hDtgt,v,hv,hEq⟩ := hRead i j hi hj u hu
    refine ⟨hDtgt,⟨v,hv,hEq⟩,fun i' j' hi' hj' => hPair i i' j j' hi hi' hj hj' u hu,?_⟩
    intro i' i'' j' j'' hi' hi'' hj' hj''
    refine ⟨⟨⟨(hMC u hu).2.2.1 j j' j'' hj hj' hj'',
      hPair i i' j j' hi hi' hj hj' u hu⟩,hPair i i'' j j'' hi hi'' hj hj'' u hu⟩,?_⟩
    change Φ i j (f1ContactToPhase (y j) u) ∈ O.O3Op i i' i''
    rw [hEq]
    exact (hSC v hv).2.2.1 i i' i'' hi hi' hi''

end ProjectiveTwistorEinsteinGerms.Cards

end
