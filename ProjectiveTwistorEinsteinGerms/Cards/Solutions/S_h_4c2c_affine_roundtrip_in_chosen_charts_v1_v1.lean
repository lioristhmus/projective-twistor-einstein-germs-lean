module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_affine_roundtrip_in_chosen_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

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

theorem S_h_4c2c_affine_roundtrip_in_chosen_charts_v1_v1
    (hComposition : T_h_4c2c_fixed_mark_canonical_affine_composition_v1) :
    T_h_4c2c_affine_roundtrip_in_chosen_charts_v1 := by
  classical
  intro ι κ Lam C D h g hC hD hh hg hId
  have hAtC := hC.1.1
  have hAtD := hD.1.1
  have hContact := hC.1.2.1.1
  have hTorsor := hC.2.2.2.1
  let K := h4CompAffHom D h g
  have hK := hComposition Lam ι κ ι C D C h g hC hD hC hh hg
  obtain ⟨_,_,_,_,_,hKMap,_⟩ := hK
  obtain ⟨_,_,_,hV,_,_,_,_,_,_,_,hCoc,_⟩ := hh
  obtain ⟨_,_,_,_,_,hMapG,_,_,_,_,_,hCocG,_⟩ := hg
  obtain ⟨_,W,hW,_,hMapEq,hCoeffs⟩ := hId
  refine ⟨W,hW,?_⟩
  intro i j x hIn hx hj y hy
  have hU : x ∈ C.U i := (hV.1 i).2 hx
  have hSelf : AtlasSame C.O C.phi (i,x) (i,x) := ar_atlasSame_refl hAtC hU
  have hxK : x ∈ K.Vsrc i := ⟨hx,j,hj,hy⟩
  have hFwdId : AtlasMapsTo C.O C.phi C.O C.phi
      (idCalibratedAffineHom C).Vsrc (idCalibratedAffineHom C).f (i,x) (i,x) :=
    ⟨(i,x),hSelf,hU,hSelf⟩
  obtain ⟨p,hp,hpV,hpF⟩ := (hMapEq (i,x) (i,x) hIn).2 hFwdId
  have hKSame : AtlasSame C.O C.phi (K.f (i,x)) (i,x) :=
    ar_atlasSame_trans hAtC (hKMap.1 (i,x) p hxK hpV hp) hpF
  have hEx : ∃ j' : κ, AtlasInChart D.O (h.f (i,x)) j' ∧
      atlasCoord D.phi (h.f (i,x)) j' ∈ g.Vsrc j' := ⟨j,hj,hy⟩
  let j₀ := Classical.choose hEx
  let y₀ := atlasCoord D.phi (h.f (i,x)) j₀
  have hSp := Classical.choose_spec hEx
  have hMid : AtlasSame D.O D.phi (j₀,y₀) (j,y) :=
    ar_atlasSame_trans hAtD (ar_atlasSame_symm hAtD ⟨hSp.1,rfl⟩) ⟨hj,rfl⟩
  have hF : K.f (i,x) = g.f (j₀,y₀) := by simp only [K,h4CompAffHom,dite_eq_left hEx,j₀,y₀]
  have hS0 : AtlasSame C.O C.phi (g.f (j₀,y₀)) (i,x) := hF ▸ hKSame
  have hSS := hMapG.1 (j₀,y₀) (j,y) hSp.2 hy hMid
  have hResult := ar_atlasSame_trans hAtC (ar_atlasSame_symm hAtC hSS) hS0
  have hci : C.c i i x = 1 := hContact.2.1 i x hU
  have hai : C.a i i x = 0 := hTorsor.2.1 i x hU
  have hOut := hCoeffs i i i x x hxK hU hIn hSelf hKSame.1 hSelf.1
  have hUnit0 : g.unit j₀ i y₀ * h.unit i j₀ x = 1 := by
    have hu : K.unit i i x = 1 := by
      simpa only [idCalibratedAffineHom,hci,one_mul] using hOut.1.symm
    simpa only [K,h4CompAffHom,dite_eq_left hEx,j₀,y₀] using hu
  have hShift0 : (g.unit j₀ i y₀)⁻¹ * h.shift i j₀ x + g.shift j₀ i y₀ = 0 := by
    have hu : K.shift i i x = 0 := by
      simpa only [idCalibratedAffineHom,hci,hai,inv_one,mul_zero,zero_add] using hOut.2.symm
    simpa only [K,h4CompAffHom,dite_eq_left hEx,j₀,y₀] using hu
  have hCocH := hCoc i i j₀ j x x hx hx hSelf hSp.1 hj
  have hCocI := hCocG j₀ j i i y₀ y hSp.2 hy hMid hS0.1 hResult.1
  rw [hci,mul_one,hai,mul_zero,zero_add] at hCocH
  have hCx : atlasCoord C.phi (g.f (j₀,y₀)) i = x := hS0.2
  dsimp only at hCocI
  rw [hCx,hci,one_mul,inv_one,one_mul,hai,add_zero] at hCocI
  refine ⟨hResult,?_,?_⟩
  · rw [hCocH.1,← mul_assoc,hCocI.1,hUnit0]
  · dsimp only [y₀] at hCocI
    rw [hCocH.2,mul_add,← mul_assoc,← mul_inv,hCocI.1,add_assoc,hCocI.2]
    exact hShift0

end ProjectiveTwistorEinsteinGerms.Cards

end
