module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_two_way_atlas_graph_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem h4c2c_lift_same_symm
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2c_lift_same_trans
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hq : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2c_lift_hol_rechart
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ)
    {f : P9Pt → ι × P9Pt} {y : P9Pt} {j k : ι}
    (hf : IsAtlasHolAt O φ f y j) (hk : AtlasInChart O (f y) k) :
    IsAtlasHolAt O φ f y k := by
  let v : P9Pt → P9Pt := fun y' => atlasCoord φ (f y') j
  have hBase := h4c2c_lift_same_trans hAt
    (h4c2c_lift_same_symm hAt (show AtlasSame O φ (f y) (j, v y) from ⟨hf.1.self_of_nhds, rfl⟩))
    (show AtlasSame O φ (f y) (k, atlasCoord φ (f y) k) from ⟨hk, rfl⟩)
  have hEvent : ∀ᶠ y' in 𝓝 y,
      AtlasInChart O (f y') k ∧ atlasCoord φ (f y') k = φ j k (v y') := by
    filter_upwards [hf.1, hf.2.continuousAt.preimage_mem_nhds ((hAt.2.1 j k).1.mem_nhds hBase.1)]
      with y' hj' hv'
    obtain ⟨hm, he⟩ := hAt.2.2.2.2.2.2.1 (f y').1 j k (f y').2 hj' hv'
    exact ⟨hm, he.symm⟩
  have hDiff := ((hAt.2.2.2.1 j k).differentiableAt ((hAt.2.1 j k).1.mem_nhds hBase.1)).comp y hf.2
  exact ⟨hEvent.mono fun _ h => h.1, hDiff.congr_of_eventuallyEq (hEvent.mono fun _ h => h.2)⟩

/-- An atlas map lifts to a target chart neighborhood that detects equality
of parent points. Its domain is the preimage of that neighborhood inside an
open fine source domain. -/
private theorem h4c2c_atlas_map_lift_to_injective_neighborhood
    {ι κ α β : Type} [Nonempty β]
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {D1 : CalibratedAffineTuple α} {D2 : CalibratedAffineTuple β}
    (ref1 : α → ι) (ref2 : β → κ)
    (hC2 : IsHoloAtlas 5 C2.U C2.O C2.phi)
    (V : ι → Set P9Pt) (W1 : α → Set P9Pt) (W2 : β → Set P9Pt)
    (f : ι × P9Pt → κ × P9Pt)
    (hf : IsAtlasMapOn C1.O C1.phi C2.O C2.phi V f)
    (hW1 : ∀ a, IsOpen (W1 a) ∧ W1 a ⊆ V (ref1 a)) (hW2 : ∀ b, IsOpen (W2 b))
    (hPres : ∀ (p q : α × P9Pt), AtlasSame D1.O D1.phi p q →
      AtlasSame C1.O C1.phi (ref1 p.1, p.2) (ref1 q.1, q.2))
    (hInj : ∀ (p q : β × P9Pt), p.2 ∈ W2 p.1 → q.2 ∈ W2 q.1 →
      AtlasSame C2.O C2.phi (ref2 p.1, p.2) (ref2 q.1, q.2) →
      AtlasSame D2.O D2.phi p q) :
    let LiftD := fun a => {y ∈ W1 a | ∃ q : β × P9Pt, q.2 ∈ W2 q.1 ∧
      AtlasSame C2.O C2.phi (f (ref1 a, y)) (ref2 q.1, q.2)}
    (∀ a, IsOpen (LiftD a)) ∧
    ∃ g : α × P9Pt → β × P9Pt,
      IsAtlasMapOn D1.O D1.phi D2.O D2.phi LiftD g ∧
      ∀ p : α × P9Pt, p.2 ∈ LiftD p.1 →
        (g p).2 ∈ W2 (g p).1 ∧
        AtlasSame C2.O C2.phi (f (ref1 p.1, p.2)) (ref2 (g p).1, (g p).2) := by
  classical
  intro LiftD
  have hLocal (p : α × P9Pt) (hp : p.2 ∈ LiftD p.1) (q : β × P9Pt)
      (hq : q.2 ∈ W2 q.1) (hSame : AtlasSame C2.O C2.phi (f (ref1 p.1, p.2)) (ref2 q.1, q.2)) :
      IsAtlasHolAt C2.O C2.phi (fun y => f (ref1 p.1, y)) p.2 (ref2 q.1) ∧
      ∀ᶠ y in 𝓝 p.2, y ∈ LiftD p.1 ∧
        AtlasInChart C2.O (f (ref1 p.1, y)) (ref2 q.1) ∧
        atlasCoord C2.phi (f (ref1 p.1, y)) (ref2 q.1) ∈ W2 q.1 := by
    obtain ⟨b, hb⟩ := hf.2 (ref1 p.1, p.2) ((hW1 p.1).2 hp.1)
    have hh := h4c2c_lift_hol_rechart hC2 hb hSame.1
    have hEq : atlasCoord C2.phi (f (ref1 p.1, p.2)) (ref2 q.1) = q.2 := hSame.2
    have hq' : atlasCoord C2.phi (f (ref1 p.1, p.2)) (ref2 q.1) ∈ W2 q.1 := by
      rw [hEq]
      exact hq
    refine ⟨hh, ?_⟩
    filter_upwards [(hW1 p.1).1.mem_nhds hp.1, hh.1,
      hh.2.continuousAt.preimage_mem_nhds ((hW2 q.1).mem_nhds hq')] with y hy hb hq
    exact ⟨⟨hy, (q.1, atlasCoord C2.phi (f (ref1 p.1, y)) (ref2 q.1)), hq, hb, rfl⟩, hb, hq⟩
  use fun a => isOpen_iff_mem_nhds.mpr fun y hy => by
    obtain ⟨q, hq, hSame⟩ := hy.2
    exact (hLocal (a, y) hy q hq hSame).2.mono fun _ h => h.1
  let default : β × P9Pt := (Classical.choice inferInstance, 0)
  let g : α × P9Pt → β × P9Pt := fun p =>
    if hp : p.2 ∈ LiftD p.1 then Classical.choose hp.2 else default
  have hg (p : α × P9Pt) (hp : p.2 ∈ LiftD p.1) :
      (g p).2 ∈ W2 (g p).1 ∧
      AtlasSame C2.O C2.phi (f (ref1 p.1, p.2)) (ref2 (g p).1, (g p).2) := by
    simpa only [g, dite_eq_left hp] using Classical.choose_spec hp.2
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · intro p q hp hq hSame
    obtain ⟨h1, hG1⟩ := hg p hp
    obtain ⟨h2, hG2⟩ := hg q hq
    have hOld := hf.1 (ref1 p.1, p.2) (ref1 q.1, q.2)
      ((hW1 p.1).2 hp.1) ((hW1 q.1).2 hq.1) (hPres p q hSame)
    exact hInj (g p) (g q) h1 h2
      (h4c2c_lift_same_trans hC2 (h4c2c_lift_same_symm hC2 hG1) (h4c2c_lift_same_trans hC2 hOld hG2))
  · intro p hp
    let q := g p
    obtain ⟨hq, hG⟩ := hg p hp
    obtain ⟨hHol, hEv⟩ := hLocal p hp q hq hG
    have hSame : ∀ᶠ y in 𝓝 p.2, AtlasSame D2.O D2.phi (g (p.1, y))
        (q.1, atlasCoord C2.phi (f (ref1 p.1, y)) (ref2 q.1)) := by
      filter_upwards [hEv] with y hy
      obtain ⟨hyD, hIn, hW⟩ := hy
      obtain ⟨hgy, hgyC⟩ := hg (p.1, y) hyD
      exact hInj _ _ hgy hW
        (h4c2c_lift_same_trans hC2 (h4c2c_lift_same_symm hC2 hgyC) ⟨hIn, rfl⟩)
    exact ⟨q.1, hSame.mono fun _ h => h.1, hHol.2.congr_of_eventuallyEq (hSame.mono fun _ h => h.2)⟩


private theorem h4c2c_graph_refl
    {ι : Type} {C : CalibratedAffineTuple ι} (hC : IsHoloAtlas 5 C.U C.O C.phi)
    {p : ι × P9Pt} (hp : p.2 ∈ C.U p.1) : AtlasSame C.O C.phi p p :=
  ⟨by rwa [(hC.2.2.1 p.1).1], (hC.2.2.1 p.1).2 _ hp⟩

private theorem h4c2c_graph_symm
    {ι : Type} {C : CalibratedAffineTuple ι} (hC : IsHoloAtlas 5 C.U C.O C.phi)
    {p q : ι × P9Pt} (h : AtlasSame C.O C.phi p q) : AtlasSame C.O C.phi q p :=
  ⟨by rw [← h.2]; exact hC.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hC.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2c_graph_trans
    {ι : Type} {C : CalibratedAffineTuple ι} (hC : IsHoloAtlas 5 C.U C.O C.phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame C.O C.phi p q) (h2 : AtlasSame C.O C.phi q r) :
    AtlasSame C.O C.phi p r := by
  have hq : C.phi p.1 q.1 p.2 ∈ C.O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hC.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2c_graph_direct
    {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hD : IsHoloAtlas 5 D.U D.O D.phi)
    (hf : IsAtlasMapOn C.O C.phi D.O D.phi V f)
    {p : ι × P9Pt} {q : κ × P9Pt} (hp : p.2 ∈ V p.1)
    (hMap : AtlasMapsTo C.O C.phi D.O D.phi V f p q) : AtlasSame D.O D.phi (f p) q := by
  obtain ⟨p0, h0, hv, hq⟩ := hMap
  exact h4c2c_graph_trans hD (hf.1 p p0 hp hv h0) hq

private theorem h4c2c_graph_restrict
    {ι κ α β : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {D1 : CalibratedAffineTuple α} {D2 : CalibratedAffineTuple β}
    (ref1 : α → ι) (ref2 : β → κ)
    (hC2 : IsHoloAtlas 5 C2.U C2.O C2.phi) (hD1 : IsHoloAtlas 5 D1.U D1.O D1.phi)
    {V : ι → Set P9Pt} {W1 : α → Set P9Pt} {W2 : β → Set P9Pt}
    {f : ι × P9Pt → κ × P9Pt} {g : α × P9Pt → β × P9Pt}
    (hf : IsAtlasMapOn C1.O C1.phi C2.O C2.phi V f)
    (hW1V : ∀ a, W1 a ⊆ V (ref1 a)) (hW1U : ∀ a, W1 a ⊆ D1.U a)
    (hPres1 : ∀ (p q : α × P9Pt), AtlasSame D1.O D1.phi p q →
      AtlasSame C1.O C1.phi (ref1 p.1, p.2) (ref1 q.1, q.2))
    (hPres2 : ∀ (p q : β × P9Pt), AtlasSame D2.O D2.phi p q →
      AtlasSame C2.O C2.phi (ref2 p.1, p.2) (ref2 q.1, q.2))
    (hInj2 : ∀ (p q : β × P9Pt), p.2 ∈ W2 p.1 → q.2 ∈ W2 q.1 →
      AtlasSame C2.O C2.phi (ref2 p.1, p.2) (ref2 q.1, q.2) → AtlasSame D2.O D2.phi p q) :
    let G := fun a => {y ∈ W1 a | ∃ q : β × P9Pt, q.2 ∈ W2 q.1 ∧
      AtlasSame C2.O C2.phi (f (ref1 a, y)) (ref2 q.1, q.2)}
    (∀ p : α × P9Pt, p.2 ∈ G p.1 →
      (g p).2 ∈ W2 (g p).1 ∧
      AtlasSame C2.O C2.phi (f (ref1 p.1, p.2)) (ref2 (g p).1, (g p).2)) →
    (∀ p q, AtlasMapsTo D1.O D1.phi D2.O D2.phi G g p q →
      AtlasMapsTo C1.O C1.phi C2.O C2.phi V f (ref1 p.1, p.2) (ref2 q.1, q.2)) ∧
    (∀ (p : α × P9Pt) (q : β × P9Pt), p.2 ∈ W1 p.1 → q.2 ∈ W2 q.1 →
      AtlasMapsTo C1.O C1.phi C2.O C2.phi V f (ref1 p.1, p.2) (ref2 q.1, q.2) →
      AtlasMapsTo D1.O D1.phi D2.O D2.phi G g p q) := by
  intro G hg
  constructor
  · rintro p q ⟨p0, hp0, hpV, hq⟩
    refine ⟨(ref1 p0.1, p0.2), hPres1 p p0 hp0, hW1V p0.1 hpV.1, ?_⟩
    exact h4c2c_graph_trans hC2 (hg p0 hpV).2 (hPres2 (g p0) q hq)
  · intro p q hp hq hMap
    have hqParent := h4c2c_graph_direct hC2 hf (hW1V p.1 hp) hMap
    have hpg : p.2 ∈ G p.1 := ⟨hp, q, hq, hqParent⟩
    obtain ⟨hgw, hgPar⟩ := hg p hpg
    have hFine := hInj2 (g p) q hgw hq (h4c2c_graph_trans hC2 (h4c2c_graph_symm hC2 hgPar) hqParent)
    exact ⟨p, h4c2c_graph_refl hD1 (hW1U p.1 hp), hpg, hFine⟩

/-- The actual forward and inverse parent graphs lift to mutual inverse
graphs on open fine neighborhoods where parent points are detected. The
lift has the same parent graph and reflects it on the supplied fine sets. -/
private theorem h4c2c_atlas_two_way_graph_pullback
    {ι κ α β : Type} [Nonempty α] [Nonempty β]
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {D1 : CalibratedAffineTuple α} {D2 : CalibratedAffineTuple β}
    (ref1 : α → ι) (ref2 : β → κ)
    (hC1 : IsHoloAtlas 5 C1.U C1.O C1.phi) (hC2 : IsHoloAtlas 5 C2.U C2.O C2.phi)
    (hD1 : IsHoloAtlas 5 D1.U D1.O D1.phi) (hD2 : IsHoloAtlas 5 D2.U D2.O D2.phi)
    (h : CalibratedAffineHom ι κ) (W1 : α → Set P9Pt) (W2 : β → Set P9Pt)
    (hV1 : ∀ a, h.Vsrc a ⊆ C1.U a) (hV2 : ∀ b, h.Vtgt b ⊆ C2.U b)
    (hf : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f)
    (hg : IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv)
    (hBij : ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q ↔
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p)
    (hW1 : ∀ a, IsOpen (W1 a) ∧ W1 a ⊆ h.Vsrc (ref1 a) ∧ W1 a ⊆ D1.U a)
    (hW2 : ∀ b, IsOpen (W2 b) ∧ W2 b ⊆ h.Vtgt (ref2 b) ∧ W2 b ⊆ D2.U b)
    (hPres1 : ∀ (p q : α × P9Pt), AtlasSame D1.O D1.phi p q →
      AtlasSame C1.O C1.phi (ref1 p.1, p.2) (ref1 q.1, q.2))
    (hPres2 : ∀ (p q : β × P9Pt), AtlasSame D2.O D2.phi p q →
      AtlasSame C2.O C2.phi (ref2 p.1, p.2) (ref2 q.1, q.2))
    (hInj1 : ∀ (p q : α × P9Pt), p.2 ∈ W1 p.1 → q.2 ∈ W1 q.1 →
      AtlasSame C1.O C1.phi (ref1 p.1, p.2) (ref1 q.1, q.2) → AtlasSame D1.O D1.phi p q)
    (hInj2 : ∀ (p q : β × P9Pt), p.2 ∈ W2 p.1 → q.2 ∈ W2 q.1 →
      AtlasSame C2.O C2.phi (ref2 p.1, p.2) (ref2 q.1, q.2) → AtlasSame D2.O D2.phi p q) :
    let V1 := fun a => {y ∈ W1 a | ∃ q : β × P9Pt, q.2 ∈ W2 q.1 ∧
      AtlasSame C2.O C2.phi (h.f (ref1 a, y)) (ref2 q.1, q.2)}
    let V2 := fun b => {y ∈ W2 b | ∃ p : α × P9Pt, p.2 ∈ W1 p.1 ∧
      AtlasSame C1.O C1.phi (h.fInv (ref2 b, y)) (ref1 p.1, p.2)}
    (∀ a, IsOpen (V1 a) ∧ V1 a ⊆ D1.U a) ∧ (∀ b, IsOpen (V2 b) ∧ V2 b ⊆ D2.U b) ∧
    ∃ f : α × P9Pt → β × P9Pt, ∃ g : β × P9Pt → α × P9Pt,
      IsAtlasMapOn D1.O D1.phi D2.O D2.phi V1 f ∧
      IsAtlasMapOn D2.O D2.phi D1.O D1.phi V2 g ∧
      (∀ p : α × P9Pt, p.2 ∈ V1 p.1 → (f p).2 ∈ V2 (f p).1 ∧
        AtlasSame C2.O C2.phi (h.f (ref1 p.1, p.2)) (ref2 (f p).1, (f p).2)) ∧
      (∀ q : β × P9Pt, q.2 ∈ V2 q.1 → (g q).2 ∈ V1 (g q).1 ∧
        AtlasSame C1.O C1.phi (h.fInv (ref2 q.1, q.2)) (ref1 (g q).1, (g q).2)) ∧
      (∀ p q, AtlasMapsTo D1.O D1.phi D2.O D2.phi V1 f p q ↔
        AtlasMapsTo D2.O D2.phi D1.O D1.phi V2 g q p) ∧
      (∀ p q, AtlasMapsTo D1.O D1.phi D2.O D2.phi V1 f p q →
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (ref1 p.1, p.2) (ref2 q.1, q.2)) ∧
      (∀ (p : α × P9Pt) (q : β × P9Pt), p.2 ∈ W1 p.1 → q.2 ∈ W2 q.1 →
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (ref1 p.1, p.2) (ref2 q.1, q.2) →
        AtlasMapsTo D1.O D1.phi D2.O D2.phi V1 f p q) := by
  intro V1 V2
  obtain ⟨hOpen1, f, hF, hFP⟩ := h4c2c_atlas_map_lift_to_injective_neighborhood ref1 ref2 hC2
    h.Vsrc W1 W2 h.f hf (fun a => ⟨(hW1 a).1, (hW1 a).2.1⟩) (fun b => (hW2 b).1) hPres1 hInj2
  obtain ⟨hOpen2, g, hG, hGP⟩ := h4c2c_atlas_map_lift_to_injective_neighborhood ref2 ref1 hC1
    h.Vtgt W2 W1 h.fInv hg (fun b => ⟨(hW2 b).1, (hW2 b).2.1⟩) (fun a => (hW1 a).1) hPres2 hInj1
  obtain ⟨hFPush, hFBack⟩ := h4c2c_graph_restrict ref1 ref2 hC2 hD1
    hf (fun a => (hW1 a).2.1) (fun a => (hW1 a).2.2) hPres1 hPres2 hInj2 hFP
  obtain ⟨hGPush, hGBack⟩ := h4c2c_graph_restrict ref2 ref1 hC1 hD2
    hg (fun b => (hW2 b).2.1) (fun b => (hW2 b).2.2) hPres2 hPres1 hInj1 hGP
  have hFInto (p : α × P9Pt) (hp : p.2 ∈ V1 p.1) : (f p).2 ∈ V2 (f p).1 := by
    obtain ⟨hFW, hFS⟩ := hFP p hp
    have hpV : p.2 ∈ h.Vsrc (ref1 p.1) := (hW1 p.1).2.1 hp.1
    have hParF : AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f
        (ref1 p.1, p.2) (ref2 (f p).1, (f p).2) :=
      ⟨_, h4c2c_graph_refl hC1 (hV1 _ hpV), hpV, hFS⟩
    have hBack := h4c2c_graph_direct hC1 hg ((hW2 (f p).1).2.1 hFW) ((hBij _ _).mp hParF)
    exact ⟨hFW, p, hp.1, hBack⟩
  have hGInto (q : β × P9Pt) (hq : q.2 ∈ V2 q.1) : (g q).2 ∈ V1 (g q).1 := by
    obtain ⟨hGW, hGS⟩ := hGP q hq
    have hqV : q.2 ∈ h.Vtgt (ref2 q.1) := (hW2 q.1).2.1 hq.1
    have hParG : AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv
        (ref2 q.1, q.2) (ref1 (g q).1, (g q).2) :=
      ⟨_, h4c2c_graph_refl hC2 (hV2 _ hqV), hqV, hGS⟩
    have hBack := h4c2c_graph_direct hC2 hf ((hW1 (g q).1).2.1 hGW) ((hBij _ _).mpr hParG)
    exact ⟨hGW, q, hq.1, hBack⟩
  refine ⟨fun a => ⟨hOpen1 a, fun _ hq => (hW1 a).2.2 hq.1⟩,
    fun b => ⟨hOpen2 b, fun _ hq => (hW2 b).2.2 hq.1⟩, f, g, hF, hG,
    fun p hp => ⟨hFInto p hp, (hFP p hp).2⟩, fun q hq => ⟨hGInto q hq, (hGP q hq).2⟩,
    ?_, hFPush, hFBack⟩
  intro p q
  constructor
  · rintro ⟨p0, hp0, hpV, hq⟩
    have hqV := hFInto p0 hpV
    have hOld := hFPush p0 (f p0) ⟨p0, h4c2c_graph_refl hD1 ((hW1 p0.1).2.2 hpV.1),
      hpV, h4c2c_graph_refl hD2 ((hW2 (f p0).1).2.2 hqV.1)⟩
    have hFine := hGBack (f p0) p0 hqV.1 hpV.1 ((hBij _ _).mp hOld)
    have hDirect := h4c2c_graph_direct hD1 hG hqV hFine
    exact ⟨f p0, h4c2c_graph_symm hD2 hq, hqV, h4c2c_graph_trans hD1 hDirect (h4c2c_graph_symm hD1 hp0)⟩
  · rintro ⟨q0, hq0, hqV, hp⟩
    have hpV := hGInto q0 hqV
    have hOld := hGPush q0 (g q0) ⟨q0, h4c2c_graph_refl hD2 ((hW2 q0.1).2.2 hqV.1),
      hqV, h4c2c_graph_refl hD1 ((hW1 (g q0).1).2.2 hpV.1)⟩
    have hFine := hFBack (g q0) q0 hpV.1 hqV.1 ((hBij _ _).mpr hOld)
    have hDirect := h4c2c_graph_direct hD2 hF hpV hFine
    exact ⟨g q0, h4c2c_graph_symm hD1 hp, hpV, h4c2c_graph_trans hD2 hDirect (h4c2c_graph_symm hD2 hq0)⟩


/-- The two lifted maps satisfy the actual inverse graph law. -/
theorem S_h_4c2c_two_way_atlas_graph_v1_v1 : T_h_4c2c_two_way_atlas_graph_v1 := by
  intro ι κ α β _ _ C1 C2 D1 D2 ref1 ref2 h W1 W2
    hC1 hC2 hD1 hD2 hV1 hV2 hf hg hBij hW1 hW2 hPres1 hPres2 hInj1 hInj2
  exact h4c2c_atlas_two_way_graph_pullback ref1 ref2 hC1 hC2 hD1 hD2 h W1 W2
    hV1 hV2 hf hg hBij hW1 hW2 hPres1 hPres2 hInj1 hInj2

end ProjectiveTwistorEinsteinGerms.Cards

end
