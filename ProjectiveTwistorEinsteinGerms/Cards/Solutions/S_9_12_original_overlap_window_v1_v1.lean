module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_overlap_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

private theorem owSymm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem owTrans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {p q r : ι × P9Pt} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨h.1, by rw [← h.2, h₁.2, h₂.2]⟩

/-- Precompose with the identity to include every source representative of
the sky. On the rigidity neighborhood the comparison graph contains the
literal inclusions, so its inverse identifies both ends of any old overlap. -/
theorem S_9_12_original_overlap_window_v1_v1
    (hRec : T_5_7_affine_recognition_v1)
    (hCompose : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1) :
    T_9_12_original_overlap_window_v1 := by
  intro Lam ι m O R r h_from hO hR hRef _hBase hComp
  let C := opToCalibratedAffine R
  let D := opToCalibratedAffine O
  have hC : IsCalibratedAffineObject Lam C := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD : IsCalibratedAffineObject Lam D := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtR : IsHoloAtlas 5 R.UY R.OY R.phiY := hC.1.1
  have hAtO : IsHoloAtlas 5 O.UY O.OY O.phiY := hD.1.1
  let sat := h4CompAffHom C (idCalibratedAffineHom C) h_from
  have hSat : IsCalibratedAffineComparison C D sat :=
    hCompose Lam (Fin m) (Fin m) ι C C D _ _ hC hC hD (hRec.2.1.1 Lam (Fin m) C hC) hComp
  obtain ⟨V,hV,hSky,hInc⟩ := hRig.2 hO hR hRef hSat
  let W := fun i => V i ∩ sat.Vsrc i
  refine ⟨W, fun i => ⟨(hV i).1.inter (hSat.2.2.2.1.1 i).1, fun _ hx => (hV i).2 hx.1⟩,
    ?_, ?_⟩
  · intro a b z i hi
    obtain ⟨⟨k, w⟩, hp, hw⟩ := hComp.2.2.2.1.2 (R.Q 0 a b z) ⟨a, b, z, rfl⟩
    let x := atlasCoord R.phiY (R.Q 0 a b z) i
    have hq : AtlasSame R.OY R.phiY (R.Q 0 a b z) (i,x) := ⟨hi,rfl⟩
    have hSame := owTrans hAtR (owSymm hAtR hq) hp
    refine ⟨hSky a b z i hi, (hV i).2 (hSky a b z i hi), k, hSame.1, ?_⟩
    change R.phiY i k x ∈ h_from.Vsrc k
    rw [show R.phiY i k x = w from hSame.2]
    exact hw
  · have hRead (i : Fin m) (x : P9Pt) (hx : x ∈ W i) :
        AtlasMapsTo R.OY R.phiY O.OY O.phiY sat.Vsrc sat.f (i,x) (r i,x) := by
      have hU := (hV i).2 hx.1
      have hRefl : AtlasSame R.OY R.phiY (i,x) (i,x) :=
        ⟨by rw [(hAtR.2.2.1 i).1]; exact hU, (hAtR.2.2.1 i).2 x hU⟩
      have h := hInc i x hx.1 hx.2
      exact ⟨(i,x), hRefl, hx.2, h.1, h.2.1⟩
    intro i j x hx
    obtain ⟨⟨hOld,hx⟩,hy⟩ := hx
    let y := O.phiY (r i) (r j) x
    have hXY : AtlasSame O.OY O.phiY (r i,x) (r j,y) := ⟨hOld,rfl⟩
    obtain ⟨u,hu,hVu,hu'⟩ := hSat.2.2.2.2.2.2.2.1 _ _ (hRead i x hx)
    obtain ⟨v,hv,hVv,hv'⟩ := hSat.2.2.2.2.2.2.2.1 _ _ (hRead j y hy)
    have huv : AtlasSame O.OY O.phiY u v :=
      owTrans hAtO (owSymm hAtO hu) (owTrans hAtO hXY hv)
    have hMap := hSat.2.2.2.2.2.2.1.1 u v hVu hVv huv
    exact (owTrans hAtR (owSymm hAtR hu') (owTrans hAtR hMap hv')).1

end ProjectiveTwistorEinsteinGerms.Cards
end
