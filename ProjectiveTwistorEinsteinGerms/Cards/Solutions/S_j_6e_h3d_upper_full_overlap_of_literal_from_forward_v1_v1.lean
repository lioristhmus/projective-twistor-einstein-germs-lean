module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_upper_full_overlap_of_literal_from_forward_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3dFO_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3dFO_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {p q r : ι × P9Pt} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨h.1, by rw [← h.2, h₁.2, h₂.2]⟩

private lemma h3dFO_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {i : ι} {x : P9Pt} (hx : x ∈ U i) : AtlasSame O φ (i,x) (i,x) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hx, (hAt.2.2.1 i).2 x hx⟩

theorem S_j_6e_h3d_upper_full_overlap_of_literal_from_forward_v1_v1 :
    T_j_6e_h3d_upper_full_overlap_of_literal_from_forward_v1 := by
  intro m b Q B rB fromB hAtQ hAtB hIncl hVsrc hF hComp i j x hx
  obtain ⟨⟨hO,hUi⟩,hUj⟩ := hx
  let y := Q.phiY (rB i) (rB j) x
  have hQ : AtlasSame Q.OY Q.phiY (rB i,x) (rB j,y) := ⟨hO,rfl⟩
  have hRead (k : b) (z : P9Pt) (hz : z ∈ B.UY k) :
      AtlasMapsTo B.OY B.phiY Q.OY Q.phiY fromB.Vsrc fromB.f (k,z) (rB k,z) := by
    refine ⟨(k,z),h3dFO_refl hAtB hz,?_,?_⟩
    · rw [hVsrc]
      exact hz
    · rw [hF]
      exact h3dFO_refl hAtQ (hIncl k hz)
  obtain ⟨u,hu,hVu,hu'⟩ :=
    hComp.2.2.2.2.2.2.2.1 _ _ (hRead i x hUi)
  obtain ⟨v,hv,hVv,hv'⟩ :=
    hComp.2.2.2.2.2.2.2.1 _ _ (hRead j y hUj)
  have huv : AtlasSame Q.OY Q.phiY u v :=
    h3dFO_trans hAtQ (h3dFO_symm hAtQ hu) (h3dFO_trans hAtQ hQ hv)
  have hMap := hComp.2.2.2.2.2.2.1.1 u v hVu hVv huv
  exact (h3dFO_trans hAtB (h3dFO_symm hAtB hu') (h3dFO_trans hAtB hMap hv')).1

end ProjectiveTwistorEinsteinGerms.Cards
end
