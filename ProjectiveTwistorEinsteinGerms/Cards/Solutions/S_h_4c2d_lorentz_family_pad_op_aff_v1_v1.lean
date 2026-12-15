module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_pad_op_aff_v1
import Mathlib.Tactic.Ring

/-!
# Solution for `T_h_4c2d_lorentz_family_pad_op_aff_v1` (S3.4b1b1)

Index padding along a retraction pair `(π, ι₀)`. The proof generalizes the padded sky family:
for an arbitrary lifted family `Q'`, the "up" tuple (all chart data pulled back along `π`, sky
family `Q'`) and the "down" tuple (original chart data, sky family `(π (Q' ..).1, (Q' ..).2)`)
are related definitionally, so every clause transfers by instantiating chart indices at `π i`;
existential chart witnesses are lifted by surjectivity of `π`. The section identity
`π (ι₀ a) = a` is used only to identify the down tuple with the original one.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

local notation "Pt5" => (Fin 5 → ℂ)

/-! ### 1. Up/down tuples and homs -/

private def s34o_dq {α₀ α : Type} (π : α → α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) : MPt → Bool → Bool → ℂ × ℂ → α₀ × Pt5 :=
  fun x a b z => (π (Q' x a b z).1, (Q' x a b z).2)

private def s34o_ol {α₀ α : Type} (ι₀ : α₀ → α) (O : IndependentOperatorTuple α₀) :
    MPt → Bool → Bool → ℂ × ℂ → α × Pt5 :=
  fun x a b z => (ι₀ (O.Q x a b z).1, (O.Q x a b z).2)

private def s34o_cl {α₀ α : Type} (ι₀ : α₀ → α) (C : CalibratedAffineTuple α₀) :
    MPt → Bool → Bool → ℂ × ℂ → α × Pt5 :=
  fun x a b z => (ι₀ (C.Q x a b z).1, (C.Q x a b z).2)

private def s34o_up {α₀ α : Type} (π : α → α₀) (O : IndependentOperatorTuple α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) : IndependentOperatorTuple α where
  UOp := fun i => O.UOp (π i)
  OOp := fun i j => O.OOp (π i) (π j)
  O3Op := fun i j k => O.O3Op (π i) (π j) (π k)
  O4Op := fun i j k l => O.O4Op (π i) (π j) (π k) (π l)
  phiOp := fun i j => O.phiOp (π i) (π j)
  COp := fun i j k => O.COp (π i) (π j) (π k)
  UY := fun i => O.UY (π i)
  OY := fun i j => O.OY (π i) (π j)
  phiY := fun i j => O.phiY (π i) (π j)
  alphaY := fun i => O.alphaY (π i)
  cY := fun i j => O.cY (π i) (π j)
  u1Torsor := fun i j => O.u1Torsor (π i) (π j)
  u1Shift := fun i j => O.u1Shift (π i) (π j)
  Q := Q'
  tau := fun x a b z i => O.tau x a b z (π i)
  e0 := O.e0
  beta0 := O.beta0
  modPatch := fun i => O.modPatch (π i)
  modDom := fun x i => O.modDom x (π i)
  modAct := fun x i => O.modAct x (π i)
  tauMod := fun x i j => O.tauMod x (π i) (π j)
  rootTrans := fun i j => O.rootTrans (π i) (π j)
  rootSquareId := fun i j => O.rootSquareId (π i) (π j)
  baseCanonFactor := fun i j => O.baseCanonFactor (π i) (π j)
  totalCanonCocycle := fun i j => O.totalCanonCocycle (π i) (π j)
  coneLocSys := O.coneLocSys
  coneFrame := O.coneFrame
  skyFrame := fun x i => O.skyFrame x (π i)

private def s34o_dn {α₀ α : Type} (π : α → α₀) (O : IndependentOperatorTuple α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) : IndependentOperatorTuple α₀ where
  UOp := O.UOp
  OOp := O.OOp
  O3Op := O.O3Op
  O4Op := O.O4Op
  phiOp := O.phiOp
  COp := O.COp
  UY := O.UY
  OY := O.OY
  phiY := O.phiY
  alphaY := O.alphaY
  cY := O.cY
  u1Torsor := O.u1Torsor
  u1Shift := O.u1Shift
  Q := s34o_dq π Q'
  tau := O.tau
  e0 := O.e0
  beta0 := O.beta0
  modPatch := O.modPatch
  modDom := O.modDom
  modAct := O.modAct
  tauMod := O.tauMod
  rootTrans := O.rootTrans
  rootSquareId := O.rootSquareId
  baseCanonFactor := O.baseCanonFactor
  totalCanonCocycle := O.totalCanonCocycle
  coneLocSys := O.coneLocSys
  coneFrame := O.coneFrame
  skyFrame := O.skyFrame

private def s34o_cup {α₀ α : Type} (π : α → α₀) (C : CalibratedAffineTuple α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) : CalibratedAffineTuple α where
  U := fun i => C.U (π i)
  O := fun i j => C.O (π i) (π j)
  phi := fun i j => C.phi (π i) (π j)
  alpha := fun i => C.alpha (π i)
  c := fun i j => C.c (π i) (π j)
  Q := Q'
  a := fun i j => C.a (π i) (π j)
  tau := fun x a b z i => C.tau x a b z (π i)
  e0 := C.e0
  beta0 := C.beta0

private def s34o_cdn {α₀ α : Type} (π : α → α₀) (C : CalibratedAffineTuple α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) : CalibratedAffineTuple α₀ where
  U := C.U
  O := C.O
  phi := C.phi
  alpha := C.alpha
  c := C.c
  Q := s34o_dq π Q'
  a := C.a
  tau := C.tau
  e0 := C.e0
  beta0 := C.beta0

private def s34o_upH {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀) (Lα : α₀ → α)
    (Lβ : β₀ → β) (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α β where
  base := h.base
  Vsrc := fun i => h.Vsrc (πα i)
  Vtgt := fun j => h.Vtgt (πβ j)
  f := fun p => (Lβ (h.f (πα p.1, p.2)).1, (h.f (πα p.1, p.2)).2)
  fInv := fun q => (Lα (h.fInv (πβ q.1, q.2)).1, (h.fInv (πβ q.1, q.2)).2)
  unit := fun i j => h.unit (πα i) (πβ j)
  shift := fun i j => h.shift (πα i) (πβ j)

private def s34o_dnH {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀) (Lα : α₀ → α)
    (Lβ : β₀ → β) (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α₀ β₀ where
  base := h.base
  Vsrc := h.Vsrc
  Vtgt := h.Vtgt
  f := fun p => (πβ (Lβ (h.f p).1), (h.f p).2)
  fInv := fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)
  unit := h.unit
  shift := h.shift

/-! ### 2. Identification of the down objects with the originals -/

private lemma s34o_dn_ol {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) : s34o_dn π O (s34o_ol ι₀ O) = O := by
  have hQ : s34o_dq π (s34o_ol ι₀ O) = O.Q :=
    funext fun x => funext fun a => funext fun b => funext fun z =>
      Prod.ext (hsec (O.Q x a b z).1) rfl
  exact congrArg (fun Q => IndependentOperatorTuple.mk O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
    O.UY O.OY O.phiY O.alphaY O.cY O.u1Torsor O.u1Shift Q O.tau O.e0 O.beta0 O.modPatch O.modDom
    O.modAct O.tauMod O.rootTrans O.rootSquareId O.baseCanonFactor O.totalCanonCocycle
    O.coneLocSys O.coneFrame O.skyFrame) hQ

private lemma s34o_cdn_eq {α₀ α : Type} {π : α → α₀} (C : CalibratedAffineTuple α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) (hQ : s34o_dq π Q' = C.Q) :
    s34o_cdn π C Q' = C :=
  congrArg (fun Q => CalibratedAffineTuple.mk C.U C.O C.phi C.alpha C.c Q C.a C.tau C.e0 C.beta0) hQ

private lemma s34o_cdn_cl {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (C : CalibratedAffineTuple α₀) : s34o_cdn π C (s34o_cl ι₀ C) = C :=
  s34o_cdn_eq C _ (funext fun x => funext fun a => funext fun b => funext fun z =>
    Prod.ext (hsec (C.Q x a b z).1) rfl)

private lemma s34o_dnH_eq {α₀ α β₀ β : Type} {πα : α → α₀} {πβ : β → β₀} {Lα : α₀ → α}
    {Lβ : β₀ → β} (hα : ∀ a, πα (Lα a) = a) (hβ : ∀ b, πβ (Lβ b) = b)
    (h : CalibratedAffineHom α₀ β₀) : s34o_dnH πα πβ Lα Lβ h = h := by
  have hf : (fun p => (πβ (Lβ (h.f p).1), (h.f p).2)) = h.f :=
    funext fun p => Prod.ext (hβ (h.f p).1) rfl
  have hg : (fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)) = h.fInv :=
    funext fun q => Prod.ext (hα (h.fInv q).1) rfl
  exact congrArg₂ (fun f g => CalibratedAffineHom.mk h.base h.Vsrc h.Vtgt f g h.unit h.shift) hf hg

/-! ### 3. Generic atlas helpers -/

private lemma s34o_isc {ι : Type} {O : ι → ι → Set Pt5} (phi : ι → ι → Pt5 → Pt5)
    {p : ι × Pt5} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma s34o_in_mem {ι : Type} {U : ι → Set Pt5} {O : ι → ι → Set Pt5}
    {phi : ι → ι → Pt5 → Pt5} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × Pt5} {j : ι} (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma s34o_same_refl {ι : Type} {U : ι → Set Pt5} {O : ι → ι → Set Pt5}
    {phi : ι → ι → Pt5 → Pt5} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × Pt5} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma s34o_same_symm {ι : Type} {U : ι → Set Pt5} {O : ι → ι → Set Pt5}
    {phi : ι → ι → Pt5 → Pt5} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × Pt5} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34o_same_trans {ι : Type} {U : ι → Set Pt5} {O : ι → ι → Set Pt5}
    {phi : ι → ι → Pt5 → Pt5} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × Pt5} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma s34o_in_same {ι : Type} {U : ι → Set Pt5} {O : ι → ι → Set Pt5}
    {phi : ι → ι → Pt5 → Pt5} (hAt : IsHoloAtlas 5 U O phi)
    {V : ι → Set Pt5} {p q : ι × Pt5} (h : AtlasSame O phi p q)
    (hp : AtlasIn O phi V p) : AtlasIn O phi V q :=
  let ⟨r, hpr, hr⟩ := hp; ⟨r, s34o_same_trans hAt (s34o_same_symm hAt h) hpr, hr⟩

private lemma s34o_atlasIn_mono {ι : Type} {O : ι → ι → Set Pt5} {phi : ι → ι → Pt5 → Pt5}
    {V V' : ι → Set Pt5} (hV : ∀ i y, y ∈ V i → y ∈ V' i) {p : ι × Pt5}
    (h : AtlasIn O phi V p) : AtlasIn O phi V' p :=
  let ⟨q, hs, hq⟩ := h; ⟨q, hs, hV _ _ hq⟩

private lemma s34o_memEq {X : Type} {x x' : X} {S : Set X} (h : x = x') (hx : x ∈ S) : x' ∈ S :=
  h ▸ hx

private lemma s34o_mS {ι κ : Type} {O : ι → ι → Set Pt5} {φ : ι → ι → Pt5 → Pt5}
    {O' : κ → κ → Set Pt5} {φ' : κ → κ → Pt5 → Pt5} {V : ι → Set Pt5} {f : ι × Pt5 → κ × Pt5}
    (hM : IsAtlasMapOn O φ O' φ' V f) {p q : ι × Pt5} (hpq : AtlasSame O φ p q)
    (hp : p.2 ∈ V p.1) (hq : q.2 ∈ V q.1) : AtlasSame O' φ' (f p) (f q) :=
  hM.1 p q hp hq hpq

private lemma s34o_nbhd_inter {ι : Type} {U : ι → Set Pt5} {O : ι → ι → Set Pt5}
    {phi : ι → ι → Pt5 → Pt5} {S : Set (ι × Pt5)} {V1 V2 : ι → Set Pt5}
    (hAt : IsHoloAtlas 5 U O phi) (h1 : IsAtlasNbhd U O phi V1 S) (h2 : IsAtlasNbhd U O phi V2 S) :
    IsAtlasNbhd U O phi (fun i => {y ∈ V1 i | ∃ j, y ∈ O i j ∧ phi i j y ∈ V2 j}) S := by
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, j, hyO, hphi⟩ =>
      Filter.mem_of_superset (((h1.1 i).1.inter ((hAt.2.2.2.1 i j).continuousOn.isOpen_inter_preimage
        (hAt.2.1 i j).1 (h2.1 j).1)).mem_nhds ⟨hy1, hyO, hphi⟩)
        fun _ ⟨hz1, hzO, hz2⟩ => ⟨hz1, j, hzO, hz2⟩, fun _ hy => (h1.1 i).2 hy.1⟩, fun p hp => ?_⟩
  rcases h1.2 p hp with ⟨q1, hpq1, hq1⟩; rcases h2.2 p hp with ⟨q2, hpq2, hq2⟩
  have hq12 := s34o_same_trans hAt (s34o_same_symm hAt hpq1) hpq2
  exact ⟨q1, hpq1, hq1, q2.1, hq12.1, by rw [hq12.2]; exact hq2⟩

private lemma s34o_in_same_coord {ι : Type} {O : ι → ι → Set Pt5} {phi : ι → ι → Pt5 → Pt5}
    {p : ι × Pt5} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma s34o_open_atlasIn {ι κ : Type}
    {O : ι → ι → Set Pt5} {phi : ι → ι → Pt5 → Pt5}
    {U' : κ → Set Pt5} {O' : κ → κ → Set Pt5} {phi' : κ → κ → Pt5 → Pt5}
    {V : ι → Set Pt5} {f : ι × Pt5 → κ × Pt5}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j) {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  have hAux : ∀ y ∈ {y ∈ V i | AtlasInChart O' (f (i, y)) j}, ∃ W, IsOpen W ∧ y ∈ W ∧
      W ⊆ {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
      ContinuousOn (fun z => atlasCoord phi' (f (i, z)) j) W := fun y ⟨hyV, hyJ⟩ => by
    rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
    have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
      (s34o_same_trans hAt' (s34o_same_symm hAt' (s34o_in_same_coord hEvIn.self_of_nhds))
        (s34o_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with
        ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2,
      (s34o_same_trans hAt' (s34o_in_same_coord (hW0sub (hWsub hz).1.1))
        (s34o_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k :=
        (s34o_same_trans hAt' (s34o_same_symm hAt' (s34o_in_same_coord hEv'.self_of_nhds))
          (s34o_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') :=
        (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 : ContinuousAt (fun y' => phi' k' k (atlasCoord phi' (f (i, y')) k')) z :=
        ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k') (g := phi' k' k)
          hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv', hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)]
        with w hw' hwO
      exact (s34o_same_trans hAt' (s34o_in_same_coord hw') (s34o_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz =>
      (s34o_same_trans hAt' (s34o_in_same_coord (hW0sub (hWsub hz).1.1))
        (s34o_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy =>
      let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy
      (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩


/-! ### 4. Pulling atlas data back along a chart-index map -/

private lemma s34o_holoAtlas {α₀ α : Type} (π : α → α₀) (U : α₀ → Set Pt5)
    (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (h : IsHoloAtlas 5 U O φ) :
    IsHoloAtlas 5 (fun i => U (π i)) (fun i j => O (π i) (π j)) (fun i j => φ (π i) (π j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨fun i => h1 (π i), fun i j => h2 (π i) (π j), fun i => h3 (π i),
    fun i j => h4 (π i) (π j), fun i j => h5 (π i) (π j), fun i j => h6 (π i) (π j),
    fun i j l => h7 (π i) (π j) (π l), fun i j => h8 (π i) (π j)⟩

private lemma s34o_lineBundle {α₀ α : Type} (π : α → α₀) (U : α₀ → Set Pt5)
    (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (c : α₀ → α₀ → Pt5 → ℂ)
    (h : IsHoloLineBundle U O φ c) :
    IsHoloLineBundle (fun i => U (π i)) (fun i j => O (π i) (π j)) (fun i j => φ (π i) (π j))
      (fun i j => c (π i) (π j)) :=
  ⟨fun i j => h.1 (π i) (π j), fun i => h.2.1 (π i), fun i j l => h.2.2 (π i) (π j) (π l)⟩

private lemma s34o_contact {α₀ α : Type} (π : α → α₀) (U : α₀ → Set Pt5)
    (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (al : α₀ → Pt5 → (Pt5 →L[ℂ] ℂ))
    (c : α₀ → α₀ → Pt5 → ℂ) (h : IsHoloContact U O φ al c) :
    IsHoloContact (fun i => U (π i)) (fun i j => O (π i) (π j)) (fun i j => φ (π i) (π j))
      (fun i => al (π i)) (fun i j => c (π i) (π j)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨s34o_lineBundle π U O φ c h1, fun i => h2 (π i), fun i => h3 (π i), fun i => h4 (π i),
    fun i j => h5 (π i) (π j)⟩

private lemma s34o_torsor {α₀ α : Type} (π : α → α₀) (U : α₀ → Set Pt5)
    (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (c a : α₀ → α₀ → Pt5 → ℂ)
    (h : IsCalibratedAffineTorsor U O φ c a) :
    IsCalibratedAffineTorsor (fun i => U (π i)) (fun i j => O (π i) (π j))
      (fun i j => φ (π i) (π j)) (fun i j => c (π i) (π j)) (fun i j => a (π i) (π j)) :=
  ⟨fun i j => h.1 (π i) (π j), fun i => h.2.1 (π i), fun i j k => h.2.2 (π i) (π j) (π k)⟩

private lemma s34o_atlasIn {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π)
    (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (V : α₀ → Set Pt5) (p : α × Pt5) :
    AtlasIn (fun i j => O (π i) (π j)) (fun i j => φ (π i) (π j)) (fun i => V (π i)) p ↔
      AtlasIn O φ V (π p.1, p.2) := by
  constructor
  · rintro ⟨q, h1, h2⟩
    exact ⟨(π q.1, q.2), h1, h2⟩
  · rintro ⟨⟨c, y⟩, h1, h2⟩
    obtain ⟨i, rfl⟩ := hs c
    exact ⟨(i, y), h1, h2⟩

private lemma s34o_nbhd {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π)
    (U : α₀ → Set Pt5) (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (V : α₀ → Set Pt5)
    (Qs : Bool → Bool → ℂ × ℂ → α × Pt5)
    (h : IsAtlasNbhd U O φ V {p | ∃ a b z, p = (π (Qs a b z).1, (Qs a b z).2)}) :
    IsAtlasNbhd (fun i => U (π i)) (fun i j => O (π i) (π j)) (fun i j => φ (π i) (π j))
      (fun i => V (π i)) {p | ∃ a b z, p = Qs a b z} := by
  refine ⟨fun i => h.1 (π i), ?_⟩
  rintro p ⟨a, b, z, rfl⟩
  obtain ⟨⟨c, y⟩, h1, h2⟩ := h.2 (π (Qs a b z).1, (Qs a b z).2) ⟨a, b, z, rfl⟩
  obtain ⟨i, rfl⟩ := hs c
  exact ⟨(i, y), h1, h2⟩

private lemma s34o_mapsTo {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀)
    (hsα : Function.Surjective πα)
    (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (O' : β₀ → β₀ → Set Pt5)
    (φ' : β₀ → β₀ → Pt5 → Pt5) (V : α₀ → Set Pt5) (f : α₀ × Pt5 → β₀ × Pt5) (L : β₀ → β)
    (p : α × Pt5) (q : β × Pt5) :
    AtlasMapsTo (fun i j => O (πα i) (πα j)) (fun i j => φ (πα i) (πα j))
        (fun i j => O' (πβ i) (πβ j)) (fun i j => φ' (πβ i) (πβ j)) (fun i => V (πα i))
        (fun p => (L (f (πα p.1, p.2)).1, (f (πα p.1, p.2)).2)) p q ↔
      AtlasMapsTo O φ O' φ' V (fun p => (πβ (L (f p).1), (f p).2)) (πα p.1, p.2) (πβ q.1, q.2) := by
  constructor
  · rintro ⟨p₀, h1, h2, h3⟩
    exact ⟨(πα p₀.1, p₀.2), h1, h2, h3⟩
  · rintro ⟨⟨c, y⟩, h1, h2, h3⟩
    obtain ⟨i, rfl⟩ := hsα c
    exact ⟨(i, y), h1, h2, h3⟩

private lemma s34o_mapOn {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀)
    (hsβ : Function.Surjective πβ)
    (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5) (O' : β₀ → β₀ → Set Pt5)
    (φ' : β₀ → β₀ → Pt5 → Pt5) (V : α₀ → Set Pt5) (f : α₀ × Pt5 → β₀ × Pt5) (L : β₀ → β)
    (H : IsAtlasMapOn O φ O' φ' V (fun p => (πβ (L (f p).1), (f p).2))) :
    IsAtlasMapOn (fun i j => O (πα i) (πα j)) (fun i j => φ (πα i) (πα j))
      (fun i j => O' (πβ i) (πβ j)) (fun i j => φ' (πβ i) (πβ j)) (fun i => V (πα i))
      (fun p => (L (f (πα p.1, p.2)).1, (f (πα p.1, p.2)).2)) := by
  refine ⟨fun p q hp hq hpq => H.1 (πα p.1, p.2) (πα q.1, q.2) hp hq hpq, fun p hp => ?_⟩
  obtain ⟨j₀, hj⟩ := H.2 (πα p.1, p.2) hp
  obtain ⟨j, rfl⟩ := hsβ j₀
  exact ⟨j, hj⟩

private lemma s34o_inC {β₀ β : Type} {πβ : β → β₀} {Lβ : β₀ → β} (hβ : ∀ b, πβ (Lβ b) = b)
    (O : β₀ → β₀ → Set Pt5) (P : β₀ × Pt5) (j : β) :
    AtlasInChart (fun a b => O (πβ a) (πβ b)) (Lβ P.1, P.2) j ↔ AtlasInChart O P (πβ j) := by
  show P.2 ∈ O (πβ (Lβ P.1)) (πβ j) ↔ P.2 ∈ O P.1 (πβ j)
  rw [hβ]

private lemma s34o_coordC {β₀ β : Type} {πβ : β → β₀} {Lβ : β₀ → β} (hβ : ∀ b, πβ (Lβ b) = b)
    (φ : β₀ → β₀ → Pt5 → Pt5) (P : β₀ × Pt5) (j : β) :
    atlasCoord (fun a b => φ (πβ a) (πβ b)) (Lβ P.1, P.2) j = atlasCoord φ P (πβ j) := by
  show φ (πβ (Lβ P.1)) (πβ j) P.2 = φ P.1 (πβ j) P.2
  rw [hβ]

private lemma s34o_sameC {β₀ β : Type} {πβ : β → β₀} {Lβ : β₀ → β} (hβ : ∀ b, πβ (Lβ b) = b)
    {O : β₀ → β₀ → Set Pt5} {φ : β₀ → β₀ → Pt5 → Pt5} {P P' : β₀ × Pt5}
    (h : AtlasSame O φ P P') :
    AtlasSame (fun a b => O (πβ a) (πβ b)) (fun a b => φ (πβ a) (πβ b))
      (Lβ P.1, P.2) (Lβ P'.1, P'.2) := by
  show P.2 ∈ O (πβ (Lβ P.1)) (πβ (Lβ P'.1)) ∧ φ (πβ (Lβ P.1)) (πβ (Lβ P'.1)) P.2 = P'.2
  simp only [hβ]
  exact h

/-! ### 5. Skies, sky incidences and calibrated affine objects -/

private lemma s34o_skyAt {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π)
    (U : α₀ → Set Pt5) (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5)
    (al : α₀ → Pt5 → (Pt5 →L[ℂ] ℂ)) (c : α₀ → α₀ → Pt5 → ℂ)
    (hA : IsHoloAtlas 5 U O φ) (hLB : IsHoloLineBundle U O φ c)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) (x : MPt)
    (h : IsSkyAt O φ al c (s34o_dq π Q') x) :
    IsSkyAt (fun i j => O (π i) (π j)) (fun i j => φ (π i) (π j)) (fun i => al (π i))
      (fun i j => c (π i) (π j)) Q' x := by
  obtain ⟨h1, ⟨h2a, h2b⟩, h3, ⟨s, hs1, hs2⟩, h5, h6, h7⟩ := h
  refine ⟨h1, ⟨h2a, fun a b z j => h2b a b z (π j)⟩, fun a b z j => h3 a b z (π j),
    ⟨fun a b z j => s a b z (π j),
      ⟨fun a b i => hs1.1 a b (π i), fun a b z i j => hs1.2.1 a b z (π i) (π j),
        fun b z i => hs1.2.2.1 b z (π i), fun a z i => hs1.2.2.2 a z (π i)⟩,
      fun a b z i => hs2 a b z (π i)⟩,
    fun v hv => h5 v fun a b z j₀ hj => ?_, fun s' hS => ?_, fun a b z j => h7 a b z (π j)⟩
  · obtain ⟨j, rfl⟩ := hs j₀
    exact hv a b z j hj
  · have hr : ∀ j₀ : α₀, π (Function.surjInv hs j₀) = j₀ := Function.surjInv_eq hs
    have key2 : ∀ (a b : Bool) (z : ℂ × ℂ) (i j : α), π i = π j →
        AtlasInChart (fun i j => O (π i) (π j)) (Q' x a b z) i → s' a b z j = s' a b z i := by
      intro a b z i j hij hi
      have hj : AtlasInChart (fun i j => O (π i) (π j)) (Q' x a b z) j := by
        show (Q' x a b z).2 ∈ O (π (Q' x a b z).1) (π j)
        rw [← hij]
        exact hi
      have hU : φ (π (Q' x a b z).1) (π i) (Q' x a b z).2 ∈ U (π i) :=
        (hA.2.1 (π i) (π (Q' x a b z).1)).2 (hA.2.2.2.2.1 (π (Q' x a b z).1) (π i) hi)
      have h1' : c (π i) (π j) (φ (π (Q' x a b z).1) (π i) (Q' x a b z).2) = 1 := by
        rw [← hij]
        exact hLB.2.1 (π i) _ hU
      exact (hS.2.1 a b z i j hi hj).trans ((congrArg (· * s' a b z i) h1').trans (one_mul _))
    have hS0 : IsSkyLineSection O φ c (s34o_dq π Q' x) 0 0
        (fun a b z j₀ => s' a b z (Function.surjInv hs j₀)) := by
      refine ⟨fun a b j₀ => ?_, fun a b z i₀ j₀ => ?_, fun b z i₀ => ?_, fun a z i₀ => ?_⟩
      · have K : ∀ (i : α) (k : α₀), π i = k →
            DifferentiableOn ℂ (fun z => s' a b z i) {z | AtlasInChart O (s34o_dq π Q' x a b z) k} := by
          rintro i _ rfl
          exact hS.1 a b i
        exact K _ j₀ (hr j₀)
      · have K : ∀ (i j : α) (i₁ j₁ : α₀), π i = i₁ → π j = j₁ →
            AtlasInChart O (s34o_dq π Q' x a b z) i₁ → AtlasInChart O (s34o_dq π Q' x a b z) j₁ →
            s' a b z j = c i₁ j₁ (atlasCoord φ (s34o_dq π Q' x a b z) i₁) * s' a b z i := by
          rintro i j _ _ rfl rfl
          exact hS.2.1 a b z i j
        exact K _ _ i₀ j₀ (hr i₀) (hr j₀)
      · have K : ∀ (i : α) (k : α₀), π i = k → z.1 ≠ 0 →
            AtlasInChart O (s34o_dq π Q' x false b z) k →
            AtlasInChart O (s34o_dq π Q' x true b (z.1⁻¹, z.2)) k →
            s' false b z i = z.1 ^ (0 : ℤ) * s' true b (z.1⁻¹, z.2) i := by
          rintro i _ rfl
          exact hS.2.2.1 b z i
        exact K _ i₀ (hr i₀)
      · have K : ∀ (i : α) (k : α₀), π i = k → z.2 ≠ 0 →
            AtlasInChart O (s34o_dq π Q' x a false z) k →
            AtlasInChart O (s34o_dq π Q' x a true (z.1, z.2⁻¹)) k →
            s' a false z i = z.2 ^ (0 : ℤ) * s' a true (z.1, z.2⁻¹) i := by
          rintro i _ rfl
          exact hS.2.2.2 a z i
        exact K _ i₀ (hr i₀)
    obtain ⟨v, hv⟩ := h6 _ hS0
    refine ⟨v, fun a b z j hj => ?_⟩
    have hj' : AtlasInChart (fun i j => O (π i) (π j)) (Q' x a b z) (Function.surjInv hs (π j)) := by
      show (Q' x a b z).2 ∈ O (π (Q' x a b z).1) (π (Function.surjInv hs (π j)))
      rw [hr]
      exact hj
    exact (key2 a b z _ j (hr (π j)) hj').trans (hv a b z (π j) hj)

private lemma s34o_skyInc {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π)
    (U : α₀ → Set Pt5) (O : α₀ → α₀ → Set Pt5) (φ : α₀ → α₀ → Pt5 → Pt5)
    (al : α₀ → Pt5 → (Pt5 →L[ℂ] ℂ)) (c : α₀ → α₀ → Pt5 → ℂ)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5)
    (h : IsSkyIncidence U O φ al c (s34o_dq π Q')) :
    IsSkyIncidence (fun i => U (π i)) (fun i j => O (π i) (π j)) (fun i j => φ (π i) (π j))
      (fun i => al (π i)) (fun i j => c (π i) (π j)) Q' := by
  obtain ⟨hA, hC, ⟨W, hW, hH⟩, hE⟩ := h
  refine ⟨s34o_holoAtlas π U O φ hA, s34o_contact π U O φ al c hC, ⟨W, hW, fun a b y hy => ?_⟩,
    Filter.Eventually.mono hE fun x hx => s34o_skyAt π hs U O φ al c hA hC.1 Q' x hx⟩
  obtain ⟨j₀, hj⟩ := hH a b y hy
  obtain ⟨j, rfl⟩ := hs j₀
  exact ⟨j, hj⟩

private lemma s34o_calObj {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π) (Lam : ℂ)
    (C : CalibratedAffineTuple α₀) (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5)
    (h : IsCalibratedAffineObject Lam (s34o_cdn π C Q')) :
    IsCalibratedAffineObject Lam (s34o_cup π C Q') := by
  obtain ⟨hI, h2, h3, hT, hL, he, hb, heb, h9, hP, hR⟩ := h
  refine ⟨s34o_skyInc π hs C.U C.O C.phi C.alpha C.c Q' hI, fun b z2 => ?_, fun a z1 => ?_,
    s34o_torsor π C.U C.O C.phi C.c C.a hT, ?_, he, hb, heb,
    fun a b z i => h9 a b z (π i), ?_, fun g hg => hR g ?_⟩
  · obtain ⟨p, hp, hq⟩ := h2 b z2
    exact ⟨p, hp, fun a z1 j hj => hq a z1 (π j) hj⟩
  · obtain ⟨l, hl, hq⟩ := h3 a z1
    exact ⟨l, hl, fun b z2 j hj => hq b z2 (π j) hj⟩
  · exact Filter.Eventually.mono hL fun x hx =>
      ⟨fun a b z i => hx.1 a b z (π i), fun b z i => hx.2.1 b z (π i),
        fun a z i => hx.2.2.1 a z (π i), fun a b z i j => hx.2.2.2.1 a b z (π i) (π j),
        fun a b z i => hx.2.2.2.2 a b z (π i)⟩
  · obtain ⟨W, hW, hPW⟩ := hP
    exact ⟨W, hW, fun i zc a b g z e f D S hTS => hPW (π i) zc a b g z e f D S hTS⟩
  · refine ⟨hg.1, Filter.Eventually.mono hg.2 fun x hx => ⟨hx.1, hx.2.1, fun a b z i₀ hi => ?_⟩⟩
    obtain ⟨i, rfl⟩ := hs i₀
    exact hx.2.2 a b z i hi

/-! ### 6. Operator tuples -/

private lemma s34o_atV2 {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π)
    (O : IndependentOperatorTuple α₀) (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) (x : MPt)
    (h : OpIsLocallyStandardModuleAtV2 (s34o_dn π O Q') x) :
    OpIsLocallyStandardModuleAtV2 (s34o_up π O Q') x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩ := h
  refine ⟨fun i => h1 (π i), fun i => h2 (π i), fun i => h3 (π i), fun a b q => ?_,
    fun i => h5 (π i), fun i => h6 (π i), fun i => h7 (π i), fun i => h8 (π i), fun i => h9 (π i),
    fun i => h10 (π i), fun i => h11 (π i), fun i => h12 (π i), fun i => h13 (π i),
    fun i => h14 (π i), fun i j => h15 (π i) (π j), fun i j => h16 (π i) (π j),
    fun i j => h17 (π i) (π j), fun i => h18 (π i), fun i j k => h19 (π i) (π j) (π k),
    fun i j => h20 (π i) (π j), fun i => h21 (π i), fun i j => h22 (π i) (π j)⟩
  obtain ⟨i₀, hi⟩ := h4 a b q
  obtain ⟨i, rfl⟩ := hs i₀
  exact ⟨i, hi⟩

private lemma s34o_locStd {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π)
    (O : IndependentOperatorTuple α₀) (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5)
    (h : OpIsLocallyStandardModuleV2 (s34o_dn π O Q')) :
    OpIsLocallyStandardModuleV2 (s34o_up π O Q') := by
  obtain ⟨W, hW, hWo, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := h
  exact ⟨W, hW, hWo, fun x hx => s34o_atV2 π hs O Q' x (c1 x hx), fun i => c2 (π i),
    fun i j => c3 (π i) (π j), fun i => c4 (π i), fun i j k => c5 (π i) (π j) (π k),
    fun i j => c6 (π i) (π j), fun i j => c7 (π i) (π j), fun i => c8 (π i),
    fun i j k => c9 (π i) (π j) (π k), c10, c11, c12, c13, c14⟩

private lemma s34o_margins {α₀ α : Type} (π : α → α₀)
    (O : IndependentOperatorTuple α₀) (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5)
    (h : OpHasSymbolAndRootMargins (s34o_dn π O Q')) :
    OpHasSymbolAndRootMargins (s34o_up π O Q') := by
  obtain ⟨m1, W, hW, rLo, rHi, fLo, fHi, a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨fun i j => m1 (π i) (π j), W, hW, rLo, rHi, fLo, fHi, a1, a2, a3, a4, a5,
    fun i j => a6 (π i) (π j)⟩

private lemma s34o_indep {α₀ α : Type} (π : α → α₀) (hs : Function.Surjective π) (Lam : ℂ)
    (O : IndependentOperatorTuple α₀) (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5)
    (h : IsIndependentOperatorObjectV2 Lam (s34o_dn π O Q')) :
    IsIndependentOperatorObjectV2 Lam (s34o_up π O Q') := by
  obtain ⟨hq, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hq
  obtain ⟨W, hW, hWo, hx⟩ := h9
  refine ⟨⟨fun i => q1 (π i), fun i j => q2 (π i) (π j), fun i j k => q3 (π i) (π j) (π k),
      fun i j k l => q4 (π i) (π j) (π k) (π l), fun i j => q5 (π i) (π j),
      fun i j k => q6 (π i) (π j) (π k), fun i j k l => q7 (π i) (π j) (π k) (π l),
      fun i j k => q8 (π i) (π j) (π k), fun i j k => q9 (π i) (π j) (π k),
      fun i j k l => q10 (π i) (π j) (π k) (π l)⟩,
    fun i j => h2 (π i) (π j), fun i j k => h3 (π i) (π j) (π k), fun i => h4 (π i),
    fun i => h5 (π i), fun i j => h6 (π i) (π j), fun i j k => h7 (π i) (π j) (π k),
    fun i j k l => h8 (π i) (π j) (π k) (π l), ⟨W, hW, hWo, fun x hx' a b z t ht => ?_⟩,
    fun i j => h10 (π i) (π j), fun i => h11 (π i), fun i j k => h12 (π i) (π j) (π k),
    s34o_calObj π hs Lam (opToCalibratedAffine O) Q' h13, s34o_locStd π hs O Q' h14,
    s34o_margins π O Q' h15⟩
  obtain ⟨H1, H2, H3, H4⟩ := hx x hx' a b z t ht
  exact ⟨fun i => H1 (π i), fun i j => H2 (π i) (π j), fun i j k => H3 (π i) (π j) (π k),
    fun i j k l => H4 (π i) (π j) (π k) (π l)⟩

private lemma s34o_refine {ι κ₀ κ : Type} [Fintype κ₀] [Fintype κ] (π : κ → κ₀)
    (hs : Function.Surjective π) (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × Pt5) (ref : κ₀ → ι)
    (h : IsOpFiniteRefinementV2 O (s34o_dn π R Q') ref) :
    IsOpFiniteRefinementV2 O (s34o_up π R Q') (fun i => ref (π i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩ := h
  refine ⟨fun a => h1 (π a), fun a b => h2 (π a) (π b), fun a b c => h3 (π a) (π b) (π c),
    fun a b c d => h4 (π a) (π b) (π c) (π d),
    Filter.Eventually.mono h5 fun x hx a b z => ⟨?_, fun k => (hx a b z).2 (π k)⟩,
    Filter.Eventually.mono h6 fun x hx a b z t ht =>
      ⟨fun k => (hx a b z t ht).1 (π k), fun k l => (hx a b z t ht).2 (π k) (π l)⟩,
    fun a b => h7 (π a) (π b), fun a => h8 (π a), fun a b => h9 (π a) (π b),
    fun a b => h10 (π a) (π b), fun a b c => h11 (π a) (π b) (π c),
    Filter.Eventually.mono h12 fun x hx => ⟨fun a => hx.1 (π a), fun a => hx.2.1 (π a),
      fun a b => hx.2.2.1 (π a) (π b), fun a => hx.2.2.2 (π a)⟩,
    fun a b => h13 (π a) (π b), fun a b => h14 (π a) (π b), fun a b => h15 (π a) (π b),
    fun a b => h16 (π a) (π b), h17, h18, h19, h20⟩
  obtain ⟨k₀, hk⟩ := (hx a b z).1
  obtain ⟨k, rfl⟩ := hs k₀
  exact ⟨k, hk⟩

/-! ### 7. Calibrated affine comparisons, physical arrows, germ equivalence -/

private lemma s34o_comp {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀)
    (hsα : Function.Surjective πα) (hsβ : Function.Surjective πβ)
    (C1 : CalibratedAffineTuple α₀) (C2 : CalibratedAffineTuple β₀)
    (Q1 : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) (Q2 : MPt → Bool → Bool → ℂ × ℂ → β × Pt5)
    (Lα : α₀ → α) (Lβ : β₀ → β) (h : CalibratedAffineHom α₀ β₀)
    (H : IsCalibratedAffineComparison (s34o_cdn πα C1 Q1) (s34o_cdn πβ C2 Q2)
      (s34o_dnH πα πβ Lα Lβ h)) :
    IsCalibratedAffineComparison (s34o_cup πα C1 Q1) (s34o_cup πβ C2 Q2)
      (s34o_upH πα πβ Lα Lβ h) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := H
  have m1 := fun (p : α × Pt5) (q : β × Pt5) =>
    s34o_mapsTo πα πβ hsα C1.O C1.phi C2.O C2.phi h.Vsrc h.f Lβ p q
  have m2 := fun (q : β × Pt5) (p : α × Pt5) =>
    s34o_mapsTo πβ πα hsβ C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv Lα q p
  refine ⟨h1, h2, h3, s34o_nbhd πα hsα C1.U C1.O C1.phi h.Vsrc (Q1 0) h4,
    s34o_nbhd πβ hsβ C2.U C2.O C2.phi h.Vtgt (Q2 0) h5,
    s34o_mapOn πα πβ hsβ C1.O C1.phi C2.O C2.phi h.Vsrc h.f Lβ h6,
    s34o_mapOn πβ πα hsα C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv Lα h7,
    fun p q hpq => (m2 q p).2 (h8 _ _ ((m1 p q).1 hpq)),
    fun p q hpq => (m1 p q).2 (h9 _ _ ((m2 q p).1 hpq)),
    fun i j => h10 (πα i) (πβ j), fun i y j => h11 (πα i) y (πβ j),
    fun i i2 j j2 y y2 => h12 (πα i) (πα i2) (πβ j) (πβ j2) y y2,
    Filter.Eventually.mono h13 fun x hx => ?_⟩
  obtain ⟨r1, r2, hr⟩ := hx
  refine ⟨r1, r2, fun a b z => ?_⟩
  obtain ⟨hA, hB⟩ := hr a b z
  exact ⟨(m1 (Q1 x a b z) (Q2 (h.base x) (r1 a z.1).1 (r2 b z.2).1
    ((r1 a z.1).2, (r2 b z.2).2))).2 hA, fun i j => hB (πα i) (πβ j)⟩

private lemma s34o_phys {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀)
    (hsα : Function.Surjective πα) (hsβ : Function.Surjective πβ)
    (C1 : CalibratedAffineTuple α₀) (C2 : CalibratedAffineTuple β₀)
    (Q1 : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) (Q2 : MPt → Bool → Bool → ℂ × ℂ → β × Pt5)
    (Lα : α₀ → α) (Lβ : β₀ → β) (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ)
    (phi2 psi2 : Point → Point) (h : CalibratedAffineHom α₀ β₀) (A : FullSpinGroup.Spin)
    (H : IsCalibratedAffinePhysicalArrow (s34o_cdn πα C1 Q1) (s34o_cdn πβ C2 Q2) rho2 E2 phi2 psi2
      (s34o_dnH πα πβ Lα Lβ h) A) :
    IsCalibratedAffinePhysicalArrow (s34o_cup πα C1 Q1) (s34o_cup πβ C2 Q2) rho2 E2 phi2 psi2
      (s34o_upH πα πβ Lα Lβ h) A := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := H
  have m1 := fun (p : α × Pt5) (q : β × Pt5) =>
    s34o_mapsTo πα πβ hsα C1.O C1.phi C2.O C2.phi h.Vsrc h.f Lβ p q
  have m2 := fun (q : β × Pt5) (p : α × Pt5) =>
    s34o_mapsTo πβ πα hsβ C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv Lα q p
  refine ⟨h1, h2, h3, h4, s34o_nbhd πα hsα C1.U C1.O C1.phi h.Vsrc (Q1 0) h5,
    s34o_nbhd πβ hsβ C2.U C2.O C2.phi h.Vtgt (Q2 (h.base 0)) h6,
    s34o_mapOn πα πβ hsβ C1.O C1.phi C2.O C2.phi h.Vsrc h.f Lβ h7,
    s34o_mapOn πβ πα hsα C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv Lα h8,
    fun p q hpq => (m2 q p).2 (h9 _ _ ((m1 p q).1 hpq)),
    fun p q hpq => (m1 p q).2 (h10 _ _ ((m2 q p).1 hpq)),
    fun i j => h11 (πα i) (πβ j), fun i y j => h12 (πα i) y (πβ j),
    fun i i2 j j2 y y2 => h13 (πα i) (πα i2) (πβ j) (πβ j2) y y2,
    Filter.Eventually.mono h14 fun x hx => ?_⟩
  obtain ⟨r1, r2, hr⟩ := hx
  refine ⟨r1, r2, fun a b z => ?_⟩
  obtain ⟨hA, hB⟩ := hr a b z
  exact ⟨(m1 (Q1 x a b z) (Q2 (h.base x) (r1 a z.1).1 (r2 b z.2).1
    ((r1 a z.1).2, (r2 b z.2).2))).2 hA, fun i j => hB (πα i) (πβ j)⟩

private lemma s34o_germ {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀)
    (hsα : Function.Surjective πα)
    (C1 : CalibratedAffineTuple α₀) (C2 : CalibratedAffineTuple β₀)
    (Q1 : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) (Q2 : MPt → Bool → Bool → ℂ × ℂ → β × Pt5)
    (Lα : α₀ → α) (Lβ : β₀ → β) (h1 h2 : CalibratedAffineHom α₀ β₀)
    (H : CalibratedAffineComparisonGermEq (s34o_cdn πα C1 Q1) (s34o_cdn πβ C2 Q2)
      (s34o_dnH πα πβ Lα Lβ h1) (s34o_dnH πα πβ Lα Lβ h2)) :
    CalibratedAffineComparisonGermEq (s34o_cup πα C1 Q1) (s34o_cup πβ C2 Q2)
      (s34o_upH πα πβ Lα Lβ h1) (s34o_upH πα πβ Lα Lβ h2) := by
  obtain ⟨hb, W, hW, hsub, hiff, hu⟩ := H
  have ai := fun (V : α₀ → Set Pt5) (p : α × Pt5) => s34o_atlasIn πα hsα C1.O C1.phi V p
  refine ⟨hb, fun i => W (πα i), s34o_nbhd πα hsα C1.U C1.O C1.phi W (Q1 0) hW,
    fun p hp => ?_, fun p q hp => ?_,
    fun i i2 j y y2 hy hy2 hW' hS hj hj2 =>
      hu (πα i) (πα i2) (πβ j) y y2 hy hy2 ((ai W (i, y)).1 hW') hS hj hj2⟩
  · obtain ⟨r1, r2⟩ := hsub _ ((ai W p).1 hp)
    exact ⟨(ai h1.Vsrc p).2 r1, (ai h2.Vsrc p).2 r2⟩
  · exact (s34o_mapsTo πα πβ hsα C1.O C1.phi C2.O C2.phi h1.Vsrc h1.f Lβ p q).trans
      ((hiff (πα p.1, p.2) (πβ q.1, q.2) ((ai W p).1 hp)).trans
        (s34o_mapsTo πα πβ hsα C1.O C1.phi C2.O C2.phi h2.Vsrc h2.f Lβ p q).symm)

/-! ### 8. Composition, identity and transitivity -/

private lemma s34o_h4f {ι₁ ι₂ ι₃ : Type} (C2 : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (p : ι₁ × Pt5)
    (hex : ∃ j : ι₂, AtlasInChart C2.O (h12.f p) j ∧ atlasCoord C2.phi (h12.f p) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).f p = h23.f (hex.choose, atlasCoord C2.phi (h12.f p) hex.choose) := by
  simp only [h4CompAffHom, dite_eq_left hex]

private lemma s34o_h4unit {ι₁ ι₂ ι₃ : Type} (C2 : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (i : ι₁) (k : ι₃) (y : Pt5)
    (hex : ∃ j : ι₂, AtlasInChart C2.O (h12.f (i, y)) j ∧
      atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).unit i k y =
      h23.unit hex.choose k (atlasCoord C2.phi (h12.f (i, y)) hex.choose) *
        h12.unit i hex.choose y := by
  simp only [h4CompAffHom, dite_eq_left hex]

private lemma s34o_h4shift {ι₁ ι₂ ι₃ : Type} (C2 : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (i : ι₁) (k : ι₃) (y : Pt5)
    (hex : ∃ j : ι₂, AtlasInChart C2.O (h12.f (i, y)) j ∧
      atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).shift i k y =
      (h23.unit hex.choose k (atlasCoord C2.phi (h12.f (i, y)) hex.choose))⁻¹ *
        h12.shift i hex.choose y +
      h23.shift hex.choose k (atlasCoord C2.phi (h12.f (i, y)) hex.choose) := by
  simp only [h4CompAffHom, dite_eq_left hex]

private lemma s34o_compNbhd {ι₁ ι₂ ι₃ : Type} {C1 : CalibratedAffineTuple ι₁}
    {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hA2 : IsHoloAtlas 5 C2.U C2.O C2.phi) (hC12 : IsCalibratedAffineComparison C1 C2 h12)
    (hC23 : IsCalibratedAffineComparison C2 C3 h23) :
    IsAtlasNbhd C1.U C1.O C1.phi (h4CompAffHom C2 h12 h23).Vsrc
      {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := by
  obtain ⟨-, hb0, -, hN1, -, hM1, -, -, -, -, -, -, hEv⟩ := hC12
  obtain ⟨-, -, -, hN23, -⟩ := hC23
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_, fun y hy => (hN1.1 i).2 hy.1⟩, ?_⟩
  · obtain ⟨hyV, j, hj, hv⟩ := hy
    have hO := s34o_open_atlasIn hA2 (fun i => (hN1.1 i).1) hM1 i j
    exact Filter.mem_of_superset ((hO.2.isOpen_inter_preimage hO.1 (hN23.1 j).1).mem_nhds
      ⟨⟨hyV, hj⟩, hv⟩) fun y' hy' => ⟨hy'.1.1, j, hy'.1.2, hy'.2⟩
  · rintro p ⟨a, b, z, rfl⟩
    obtain ⟨r1, r2, hr⟩ := hEv.self_of_nhds
    obtain ⟨⟨p0, hs0, hv0, hf0⟩, -⟩ := hr a b z
    obtain ⟨q1, hq1s, hq1v⟩ := hN23.2
      (C2.Q (h12.base 0) (r1 a z.1).1 (r2 b z.2).1 ((r1 a z.1).2, (r2 b z.2).2))
      ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), by rw [hb0]⟩
    have htr := s34o_same_trans hA2 hf0 hq1s
    refine ⟨p0, hs0, hv0, q1.1, htr.1, ?_⟩
    show C2.phi (h12.f p0).1 q1.1 (h12.f p0).2 ∈ h23.Vsrc q1.1
    rw [htr.2]
    exact hq1v

private lemma s34o_alg (u12a u12b u23a u23b c1 c2 c3 a1 a2 a3 s12a s12b s23a s23b : ℂ)
    (hc3 : c3 = 1) (ha3 : a3 = 0)
    (e1 : u12b * c1 = c2 * u12a) (e2 : u12b⁻¹ * a1 + s12b = c2⁻¹ * s12a + a2)
    (e3 : u23b * c2 = c3 * u23a) (e4 : u23b⁻¹ * a2 + s23b = c3⁻¹ * s23a + a3) :
    u23b * u12b * c1 = u23a * u12a ∧
      (u23b * u12b)⁻¹ * a1 + (u23b⁻¹ * s12b + s23b) = u23a⁻¹ * s12a + s23a := by
  subst hc3 ha3
  rw [one_mul] at e3
  rw [inv_one, one_mul, add_zero] at e4
  subst e3 e4
  constructor
  · calc u23b * u12b * c1 = u23b * (u12b * c1) := by ring
      _ = u23b * (c2 * u12a) := by rw [e1]
      _ = u23b * c2 * u12a := by ring
  · have e2' : s12b = c2⁻¹ * s12a + a2 - u12b⁻¹ * a1 := by
      rw [← e2]
      ring
    subst e2'
    simp only [mul_inv]
    ring

private lemma s34o_alg2 (u1 u2 u3 c1 c2 c a a1 a2 s1 s2 s3 : ℂ)
    (hc : c2 * c1 = c) (ha : a = a2 + c2⁻¹ * a1)
    (e1 : u2 * c1 = u1) (e2 : u2⁻¹ * a1 + s2 = s1)
    (e3 : u3 * c2 = u2) (e4 : u3⁻¹ * a2 + s3 = s2) :
    u3 * c = u1 ∧ u3⁻¹ * a + s3 = s1 := by
  subst hc ha e1 e2
  subst e3 e4
  constructor
  · ring
  · simp only [mul_inv]
    ring

private lemma s34o_h4 {α₀ α β₀ β γ₀ γ : Type}
    (πα : α → α₀) (πβ : β → β₀) (πγ : γ → γ₀) (Lα : α₀ → α) (Lβ : β₀ → β) (Lγ : γ₀ → γ)
    (hα : ∀ a, πα (Lα a) = a) (hβ : ∀ b, πβ (Lβ b) = b) (hγ : ∀ c, πγ (Lγ c) = c)
    (C1 : CalibratedAffineTuple α₀) (C2 : CalibratedAffineTuple β₀) (C3 : CalibratedAffineTuple γ₀)
    (Q1 : MPt → Bool → Bool → ℂ × ℂ → α × Pt5) (Q2 : MPt → Bool → Bool → ℂ × ℂ → β × Pt5)
    (Q3 : MPt → Bool → Bool → ℂ × ℂ → γ × Pt5)
    (k12 : CalibratedAffineHom α₀ β₀) (k23 : CalibratedAffineHom β₀ γ₀)
    (hA2 : IsHoloAtlas 5 C2.U C2.O C2.phi) (hA3 : IsHoloAtlas 5 C3.U C3.O C3.phi)
    (hCon3 : IsHoloContact C3.U C3.O C3.phi C3.alpha C3.c)
    (hT3 : IsCalibratedAffineTorsor C3.U C3.O C3.phi C3.c C3.a)
    (hC12 : IsCalibratedAffineComparison (s34o_cdn πα C1 Q1) C2 k12)
    (hC23 : IsCalibratedAffineComparison C2 C3 k23) :
    CalibratedAffineComparisonGermEq (s34o_cup πα C1 Q1) (s34o_cup πγ C3 Q3)
      (h4CompAffHom (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12) (s34o_upH πβ πγ Lβ Lγ k23))
      (s34o_upH πα πγ Lα Lγ (h4CompAffHom C2 k12 k23)) := by
  have hsα : Function.Surjective πα := fun a => ⟨Lα a, hα a⟩
  have hsβ : Function.Surjective πβ := fun b => ⟨Lβ b, hβ b⟩
  have hA3p := s34o_holoAtlas πγ C3.U C3.O C3.phi hA3
  have hN := s34o_compNbhd hA2 hC12 hC23
  obtain ⟨-, -, -, -, -, hM12, -, -, -, -, -, hK12, -⟩ := hC12
  obtain ⟨-, -, -, -, -, hM23, -, -, -, -, -, hK23, -⟩ := hC23
  have exIff : ∀ (i : α) (y : Pt5),
      (∃ j : β, AtlasInChart (s34o_cup πβ C2 Q2).O ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) j ∧
        atlasCoord (s34o_cup πβ C2 Q2).phi ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) j ∈
          (s34o_upH πβ πγ Lβ Lγ k23).Vsrc j) ↔
      (∃ j₀ : β₀, AtlasInChart C2.O (k12.f (πα i, y)) j₀ ∧
        atlasCoord C2.phi (k12.f (πα i, y)) j₀ ∈ k23.Vsrc j₀) := by
    intro i y
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨πβ j, (s34o_inC hβ C2.O (k12.f (πα i, y)) j).1 h1,
        s34o_memEq (s34o_coordC hβ C2.phi (k12.f (πα i, y)) j) h2⟩
    · rintro ⟨j₀, h1, h2⟩
      obtain ⟨j, rfl⟩ := hsβ j₀
      exact ⟨j, (s34o_inC hβ C2.O (k12.f (πα i, y)) j).2 h1,
        s34o_memEq (s34o_coordC hβ C2.phi (k12.f (πα i, y)) j).symm h2⟩
  have hVsub : ∀ (i : α) (y : Pt5),
      y ∈ (h4CompAffHom (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
        (s34o_upH πβ πγ Lβ Lγ k23)).Vsrc i ↔
      y ∈ (s34o_upH πα πγ Lα Lγ (h4CompAffHom C2 k12 k23)).Vsrc i :=
    fun i y => and_congr_right fun _ => exIff i y
  have hSameF : ∀ (i : α) (y : Pt5),
      y ∈ (h4CompAffHom (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
        (s34o_upH πβ πγ Lβ Lγ k23)).Vsrc i →
      AtlasSame (s34o_cup πγ C3 Q3).O (s34o_cup πγ C3 Q3).phi
        ((h4CompAffHom (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
          (s34o_upH πβ πγ Lβ Lγ k23)).f (i, y))
        ((s34o_upH πα πγ Lα Lγ (h4CompAffHom C2 k12 k23)).f (i, y)) := by
    intro i y hy
    have hex : ∃ j : β, AtlasInChart (s34o_cup πβ C2 Q2).O ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) j ∧
        atlasCoord (s34o_cup πβ C2 Q2).phi ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) j ∈
          (s34o_upH πβ πγ Lβ Lγ k23).Vsrc j := hy.2
    have hex0 := (exIff i y).1 hex
    have hc : atlasCoord (s34o_cup πβ C2 Q2).phi ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) hex.choose =
        atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose) :=
      s34o_coordC hβ C2.phi (k12.f (πα i, y)) hex.choose
    have hin1 := (s34o_inC hβ C2.O (k12.f (πα i, y)) hex.choose).1 hex.choose_spec.1
    have hv1 : atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose) ∈ k23.Vsrc (πβ hex.choose) :=
      s34o_memEq hc hex.choose_spec.2
    have hS2 := s34o_same_trans hA2 (s34o_same_symm hA2 (s34o_isc C2.phi hin1))
      (s34o_isc C2.phi hex0.choose_spec.1)
    have hS3 := s34o_mS hM23 hS2 hv1 hex0.choose_spec.2
    have e1 := s34o_h4f (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
      (s34o_upH πβ πγ Lβ Lγ k23) (i, y) hex
    have e2 := s34o_h4f C2 k12 k23 (πα i, y) hex0
    show AtlasSame (s34o_cup πγ C3 Q3).O (s34o_cup πγ C3 Q3).phi
      ((h4CompAffHom (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
        (s34o_upH πβ πγ Lβ Lγ k23)).f (i, y))
      (Lγ ((h4CompAffHom C2 k12 k23).f (πα i, y)).1, ((h4CompAffHom C2 k12 k23).f (πα i, y)).2)
    rw [e1, e2, hc]
    exact s34o_sameC hγ hS3
  refine ⟨Filter.EventuallyEq.rfl, fun i => (h4CompAffHom C2 k12 k23).Vsrc (πα i),
    s34o_nbhd πα hsα C1.U C1.O C1.phi (h4CompAffHom C2 k12 k23).Vsrc (Q1 0) hN,
    fun p hp => ⟨s34o_atlasIn_mono (fun i y hy => (hVsub i y).2 hy) hp, hp⟩,
    fun p q _ => ⟨fun ⟨r, hsr, hrv, hfr⟩ => ⟨r, hsr, (hVsub r.1 r.2).1 hrv,
        s34o_same_trans hA3p (s34o_same_symm hA3p (hSameF r.1 r.2 hrv)) hfr⟩,
      fun ⟨r, hsr, hrv, hfr⟩ => ⟨r, hsr, (hVsub r.1 r.2).2 hrv,
        s34o_same_trans hA3p (hSameF r.1 r.2 ((hVsub r.1 r.2).2 hrv)) hfr⟩⟩,
    fun i i2 k y y2 hy hy2 _ hS hkL hkR => ?_⟩
  have hex : ∃ j : β, AtlasInChart (s34o_cup πβ C2 Q2).O ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) j ∧
      atlasCoord (s34o_cup πβ C2 Q2).phi ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) j ∈
        (s34o_upH πβ πγ Lβ Lγ k23).Vsrc j := hy.2
  have hex0 : ∃ j₀ : β₀, AtlasInChart C2.O (k12.f (πα i2, y2)) j₀ ∧
      atlasCoord C2.phi (k12.f (πα i2, y2)) j₀ ∈ k23.Vsrc j₀ := hy2.2
  have hc : atlasCoord (s34o_cup πβ C2 Q2).phi ((s34o_upH πα πβ Lα Lβ k12).f (i, y)) hex.choose =
      atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose) :=
    s34o_coordC hβ C2.phi (k12.f (πα i, y)) hex.choose
  have hin1 := (s34o_inC hβ C2.O (k12.f (πα i, y)) hex.choose).1 hex.choose_spec.1
  have hv1 : atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose) ∈ k23.Vsrc (πβ hex.choose) :=
    s34o_memEq hc hex.choose_spec.2
  have hS' : AtlasSame C1.O C1.phi (πα i, y) (πα i2, y2) := hS
  have hy1 : y ∈ k12.Vsrc (πα i) := hy.1
  have hy21 : y2 ∈ k12.Vsrc (πα i2) := hy2.1
  have hPP := s34o_mS hM12 hS' hy1 hy21
  have hS2 := s34o_same_trans hA2 (s34o_same_symm hA2 (s34o_isc C2.phi hin1))
    (s34o_same_trans hA2 hPP (s34o_isc C2.phi hex0.choose_spec.1))
  have e1 := s34o_h4f (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
    (s34o_upH πβ πγ Lβ Lγ k23) (i, y) hex
  have hkL1 : AtlasInChart (s34o_cup πγ C3 Q3).O ((s34o_upH πβ πγ Lβ Lγ k23).f
      (hex.choose, atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose))) k := by
    rw [← hc, ← e1]
    exact hkL
  have hkL2 := (s34o_inC hγ C3.O
    (k23.f (πβ hex.choose, atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose))) k).1 hkL1
  have e2 := s34o_h4f C2 k12 k23 (πα i2, y2) hex0
  have hkR2 : AtlasInChart C3.O
      (k23.f (hex0.choose, atlasCoord C2.phi (k12.f (πα i2, y2)) hex0.choose)) (πγ k) := by
    rw [← e2]
    exact (s34o_inC hγ C3.O ((h4CompAffHom C2 k12 k23).f (πα i2, y2)) k).1 hkR
  obtain ⟨c12u, c12s⟩ := hK12 (πα i) (πα i2) (πβ hex.choose) hex0.choose y y2 hy1 hy21 hS'
    hin1 hex0.choose_spec.1
  obtain ⟨c23u, c23s⟩ := hK23 (πβ hex.choose) hex0.choose (πγ k) (πγ k) _ _ hv1
    hex0.choose_spec.2 hS2 hkL2 hkR2
  have hzU := (s34o_in_mem hA3 hkL2).2
  have hc3 := hCon3.1.2.1 (πγ k) _ hzU
  have ha3 := hT3.2.1 (πγ k) _ hzU
  have A := s34o_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc3 ha3 c12u c12s c23u c23s
  have eUR : (s34o_upH πα πγ Lα Lγ (h4CompAffHom C2 k12 k23)).unit i2 k y2 =
      k23.unit hex0.choose (πγ k) (atlasCoord C2.phi (k12.f (πα i2, y2)) hex0.choose) *
        k12.unit (πα i2) hex0.choose y2 :=
    s34o_h4unit C2 k12 k23 (πα i2) (πγ k) y2 hex0
  have eSR : (s34o_upH πα πγ Lα Lγ (h4CompAffHom C2 k12 k23)).shift i2 k y2 =
      (k23.unit hex0.choose (πγ k) (atlasCoord C2.phi (k12.f (πα i2, y2)) hex0.choose))⁻¹ *
        k12.shift (πα i2) hex0.choose y2 +
      k23.shift hex0.choose (πγ k) (atlasCoord C2.phi (k12.f (πα i2, y2)) hex0.choose) :=
    s34o_h4shift C2 k12 k23 (πα i2) (πγ k) y2 hex0
  have eUL : (h4CompAffHom (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
      (s34o_upH πβ πγ Lβ Lγ k23)).unit i k y =
      k23.unit (πβ hex.choose) (πγ k) (atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose)) *
        k12.unit (πα i) (πβ hex.choose) y :=
    (s34o_h4unit (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12) (s34o_upH πβ πγ Lβ Lγ k23)
      i k y hex).trans
      (congrArg (fun w => k23.unit (πβ hex.choose) (πγ k) w * k12.unit (πα i) (πβ hex.choose) y) hc)
  have eSL : (h4CompAffHom (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12)
      (s34o_upH πβ πγ Lβ Lγ k23)).shift i k y =
      (k23.unit (πβ hex.choose) (πγ k) (atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose)))⁻¹ *
        k12.shift (πα i) (πβ hex.choose) y +
      k23.shift (πβ hex.choose) (πγ k) (atlasCoord C2.phi (k12.f (πα i, y)) (πβ hex.choose)) :=
    (s34o_h4shift (s34o_cup πβ C2 Q2) (s34o_upH πα πβ Lα Lβ k12) (s34o_upH πβ πγ Lβ Lγ k23)
      i k y hex).trans
      (congrArg (fun w => (k23.unit (πβ hex.choose) (πγ k) w)⁻¹ *
        k12.shift (πα i) (πβ hex.choose) y + k23.shift (πβ hex.choose) (πγ k) w) hc)
  rw [eUR, eSR, eUL, eSL]
  exact A

private lemma s34o_id {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α) (hsec : ∀ a, π (ι₀ a) = a)
    (C : CalibratedAffineTuple α₀) (Q' : MPt → Bool → Bool → ℂ × ℂ → α × Pt5)
    (hA : IsHoloAtlas 5 C.U C.O C.phi) (hCon : IsHoloContact C.U C.O C.phi C.alpha C.c)
    (hT : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a)
    (hCov : ∃ W ∈ 𝓝 (0 : MPt), ∀ a b, IsAtlasHolOn C.O C.phi (W ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => (s34o_cdn π C Q').Q y.1 a b y.2)) :
    CalibratedAffineComparisonGermEq (s34o_cup π C Q') (s34o_cup π C Q')
      (s34o_upH π π ι₀ ι₀ (idCalibratedAffineHom C)) (idCalibratedAffineHom (s34o_cup π C Q')) := by
  have hAp := s34o_holoAtlas π C.U C.O C.phi hA
  have hL : ∀ r q : α × Pt5,
      AtlasSame (fun i j => C.O (π i) (π j)) (fun i j => C.phi (π i) (π j)) (ι₀ (π r.1), r.2) q ↔
      AtlasSame (fun i j => C.O (π i) (π j)) (fun i j => C.phi (π i) (π j)) r q := by
    intro r q
    show r.2 ∈ C.O (π (ι₀ (π r.1))) (π q.1) ∧ C.phi (π (ι₀ (π r.1))) (π q.1) r.2 = q.2 ↔
      r.2 ∈ C.O (π r.1) (π q.1) ∧ C.phi (π r.1) (π q.1) r.2 = q.2
    rw [hsec]
  obtain ⟨W0, hW0, hH⟩ := hCov
  refine ⟨Filter.EventuallyEq.rfl, fun i => C.U (π i),
    ⟨fun i => ⟨hA.1 (π i), fun _ hy => hy⟩, ?_⟩, fun p hp => ⟨hp, hp⟩,
    fun p q _ => ⟨fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (hL r q).1 h3⟩,
      fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (hL r q).2 h3⟩⟩,
    fun i i2 j y y2 _ _ _ hS _ hj2 => ?_⟩
  · rintro p ⟨a, b, z, rfl⟩
    obtain ⟨j₀, hj, -⟩ := hH a b (0, z) ⟨mem_of_mem_nhds hW0, trivial⟩
    have hU0 : (Q' 0 a b z).2 ∈ C.U (π (Q' 0 a b z).1) :=
      (hA.2.1 (π (Q' 0 a b z).1) j₀).2 hj.self_of_nhds
    exact ⟨Q' 0 a b z, s34o_same_refl hAp (p := Q' 0 a b z) hU0, hU0⟩
  · have hSO : y ∈ C.O (π i) (π i2) := hS.1
    have hSe : C.phi (π i) (π i2) y = y2 := hS.2
    subst hSe
    exact ⟨hCon.1.2.2 (π i) (π i2) (π j) y hSO hj2,
      (add_comm _ _).trans (hT.2.2 (π i) (π i2) (π j) y hSO hj2).symm⟩

private lemma s34o_trans {α β : Type} {C1 : CalibratedAffineTuple α}
    {C2 : CalibratedAffineTuple β} {h1 h2 h3 : CalibratedAffineHom α β}
    (hA1 : IsHoloAtlas 5 C1.U C1.O C1.phi)
    (hCon1 : IsHoloContact C1.U C1.O C1.phi C1.alpha C1.c)
    (hT1 : IsCalibratedAffineTorsor C1.U C1.O C1.phi C1.c C1.a)
    (H12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2)
    (H23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  obtain ⟨hb12, W1, hW1, hSub1, hMaps1, hU1⟩ := H12
  obtain ⟨hb23, W2, hW2, hSub2, hMaps2, hU2⟩ := H23
  have hIn1 : ∀ p, AtlasIn C1.O C1.phi
      (fun i => {y ∈ W1 i | ∃ j, y ∈ C1.O i j ∧ C1.phi i j y ∈ W2 j}) p →
      AtlasIn C1.O C1.phi W1 p :=
    fun _ h => s34o_atlasIn_mono (fun _ _ hy => hy.1) h
  have hIn2 : ∀ p, AtlasIn C1.O C1.phi
      (fun i => {y ∈ W1 i | ∃ j, y ∈ C1.O i j ∧ C1.phi i j y ∈ W2 j}) p →
      AtlasIn C1.O C1.phi W2 p := by
    rintro p ⟨q, hs, -, j, hjO, hjW⟩
    exact ⟨(j, C1.phi q.1 j q.2), s34o_same_trans hA1 hs (s34o_isc C1.phi hjO), hjW⟩
  refine ⟨hb12.trans hb23, fun i => {y ∈ W1 i | ∃ j, y ∈ C1.O i j ∧ C1.phi i j y ∈ W2 j},
    s34o_nbhd_inter hA1 hW1 hW2,
    fun p hp => ⟨(hSub1 p (hIn1 p hp)).1, (hSub2 p (hIn2 p hp)).2⟩,
    fun p q hp => (hMaps1 p q (hIn1 p hp)).trans (hMaps2 p q (hIn2 p hp)),
    fun i i3 j y y3 hy hy3 hIn hs hj1 hj3 => ?_⟩
  have hI1 := hIn1 _ hIn
  have hs' : AtlasSame C1.O C1.phi (i, y) (i3, y3) := hs
  have hyU : y ∈ C1.U i := (hA1.2.1 i i3).2 hs'.1
  have hM1 : AtlasMapsTo C1.O C1.phi C2.O C2.phi h1.Vsrc h1.f (i, y)
      (j, atlasCoord C2.phi (h1.f (i, y)) j) :=
    ⟨(i, y), s34o_same_refl hA1 (p := (i, y)) hyU, hy, s34o_isc C2.phi hj1⟩
  obtain ⟨q, hsq, hqv, hfq⟩ := (hMaps1 (i, y) _ hI1).1 hM1
  have hI2 : AtlasIn C1.O C1.phi W2 q := s34o_in_same hA1 hsq (hIn2 _ hIn)
  have hs23 : AtlasSame C1.O C1.phi q (i3, y3) := s34o_same_trans hA1 (s34o_same_symm hA1 hsq) hs'
  have hfq1 : AtlasInChart C2.O (h2.f (q.1, q.2)) j := hfq.1
  obtain ⟨hu1a, hu1b⟩ := hU1 i q.1 j y q.2 hy hqv hI1 hsq hj1 hfq1
  obtain ⟨hu2a, hu2b⟩ := hU2 q.1 i3 j q.2 y3 hqv hy3 hI2 hs23 hfq1 hj3
  have hsqO : y ∈ C1.O i q.1 := hsq.1
  have hsqe : C1.phi i q.1 y = q.2 := hsq.2
  have hmem : C1.phi i q.1 y ∈ C1.O q.1 i3 := by
    rw [hsqe]
    exact hs23.1
  have hc := hCon1.1.2.2 i q.1 i3 y hsqO hmem
  have ha := hT1.2.2 i q.1 i3 y hsqO hmem
  rw [hsqe] at hc ha
  exact s34o_alg2 _ _ _ _ _ _ _ _ _ _ _ _ hc ha hu1a hu1b hu2a hu2b

/-! ### 9. Main theorem -/

theorem S_h_4c2d_lorentz_family_pad_op_aff_v1_v1 : T_h_4c2d_lorentz_family_pad_op_aff_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α₀ α π ι₀ hsec Lam O hO
    exact s34o_indep π (fun a => ⟨ι₀ a, hsec a⟩) Lam O (s34o_ol ι₀ O)
      (by rw [s34o_dn_ol hsec]; exact hO)
  · intro α₀ α π ι₀ hsec O x hM
    exact s34o_atV2 π (fun a => ⟨ι₀ a, hsec a⟩) O (s34o_ol ι₀ O) x
      (by rw [s34o_dn_ol hsec]; exact hM)
  · intro ι κ₀ κ _ _ π ι₀ hsec O R ref hRef
    exact s34o_refine π (fun a => ⟨ι₀ a, hsec a⟩) O R (s34o_ol ι₀ R) ref
      (by rw [s34o_dn_ol hsec]; exact hRef)
  · intro α₀ α β₀ β πα ι₀α πβ ι₀β hα hβ O1 O2 h hC
    exact s34o_comp πα πβ (fun a => ⟨ι₀α a, hα a⟩) (fun b => ⟨ι₀β b, hβ b⟩)
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (s34o_cl ι₀α (opToCalibratedAffine O1)) (s34o_cl ι₀β (opToCalibratedAffine O2)) ι₀α ι₀β h
      (by rw [s34o_cdn_cl hα, s34o_cdn_cl hβ, s34o_dnH_eq hα hβ]; exact hC)
  · intro α₀ α β₀ β πα ι₀α πβ ι₀β hα hβ O1 O2 rho2 E2 phi2 psi2 h A hArr
    exact s34o_phys πα πβ (fun a => ⟨ι₀α a, hα a⟩) (fun b => ⟨ι₀β b, hβ b⟩)
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (s34o_cl ι₀α (opToCalibratedAffine O1)) (s34o_cl ι₀β (opToCalibratedAffine O2)) ι₀α ι₀β
      rho2 E2 phi2 psi2 h A
      (by rw [s34o_cdn_cl hα, s34o_cdn_cl hβ, s34o_dnH_eq hα hβ]; exact hArr)
  · intro α₀ α π ι₀ hsec O J hR
    have hs : Function.Surjective π := fun a => ⟨ι₀ a, hsec a⟩
    obtain ⟨hR1, hR2, hR3, hR4⟩ := hR
    have eC := s34o_cdn_cl hsec (opToCalibratedAffine O)
    have eK : s34o_cdn π (conjCalibratedAffineTuple (opToCalibratedAffine O))
        (conjCalibratedAffineTuple
          (s34o_cup π (opToCalibratedAffine O) (s34o_cl ι₀ (opToCalibratedAffine O)))).Q =
        conjCalibratedAffineTuple (opToCalibratedAffine O) :=
      s34o_cdn_eq _ _ (funext fun x => funext fun a => funext fun b => funext fun z =>
        Prod.ext (hsec (O.Q (LorentzWavePair.sigma x) b a (conjAngular z)).1) rfl)
    have H1 : IsCalibratedAffineComparison
        (s34o_cdn π (opToCalibratedAffine O) (s34o_cl ι₀ (opToCalibratedAffine O)))
        (s34o_cdn π (conjCalibratedAffineTuple (opToCalibratedAffine O))
          (conjCalibratedAffineTuple
            (s34o_cup π (opToCalibratedAffine O) (s34o_cl ι₀ (opToCalibratedAffine O)))).Q)
        (s34o_dnH π π ι₀ ι₀ J) := by
      rw [eC, eK, s34o_dnH_eq hsec hsec]
      exact hR1
    have H2 : IsCalibratedAffineComparison
        (s34o_cdn π (conjCalibratedAffineTuple (opToCalibratedAffine O))
          (conjCalibratedAffineTuple
            (s34o_cup π (opToCalibratedAffine O) (s34o_cl ι₀ (opToCalibratedAffine O)))).Q)
        (s34o_cdn π (opToCalibratedAffine O) (s34o_cl ι₀ (opToCalibratedAffine O)))
        (s34o_dnH π π ι₀ ι₀ (conjCalibratedAffineHom J)) := by
      rw [eC, eK, s34o_dnH_eq hsec hsec]
      exact hR2
    exact ⟨s34o_comp π π hs hs _ _ _ _ ι₀ ι₀ J H1,
      s34o_comp π π hs hs _ _ _ _ ι₀ ι₀ (conjCalibratedAffineHom J) H2, hR3, hR4⟩
  · intro α₀ α β₀ β πα ι₀α πβ ι₀β hα hβ O1 O2 h1 h2 hE
    exact s34o_germ πα πβ (fun a => ⟨ι₀α a, hα a⟩)
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (s34o_cl ι₀α (opToCalibratedAffine O1)) (s34o_cl ι₀β (opToCalibratedAffine O2)) ι₀α ι₀β h1 h2
      (by rw [s34o_cdn_cl hα, s34o_cdn_cl hβ, s34o_dnH_eq hα hβ, s34o_dnH_eq hα hβ]; exact hE)
  · intro α₀ α β₀ β γ₀ γ πα ι₀α πβ ι₀β πγ ι₀γ hα hβ hγ O1 O2 O3 h12 h23 hA2 hA3 hCon3 hT3
      hC12 hC23
    exact s34o_h4 πα πβ πγ ι₀α ι₀β ι₀γ hα hβ hγ (opToCalibratedAffine O1)
      (opToCalibratedAffine O2) (opToCalibratedAffine O3)
      (s34o_cl ι₀α (opToCalibratedAffine O1)) (s34o_cl ι₀β (opToCalibratedAffine O2))
      (s34o_cl ι₀γ (opToCalibratedAffine O3)) h12 h23 hA2 hA3 hCon3 hT3
      (by rw [s34o_cdn_cl hα]; exact hC12) hC23
  · intro α₀ α π ι₀ hsec O hA hCon hT hCov
    exact s34o_id π ι₀ hsec (opToCalibratedAffine O) (s34o_cl ι₀ (opToCalibratedAffine O))
      hA hCon hT (by rw [s34o_cdn_cl hsec]; exact hCov)
  · intro α β C1 C2 h1 h2 h3 hA1 hCon1 hT1 h12 h23
    exact s34o_trans hA1 hCon1 hT1 h12 h23

end ProjectiveTwistorEinsteinGerms.Cards

end
