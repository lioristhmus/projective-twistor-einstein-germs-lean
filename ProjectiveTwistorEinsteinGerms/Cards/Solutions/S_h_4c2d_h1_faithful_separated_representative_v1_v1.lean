module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_faithful_separated_representative_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

theorem S_h_4c2d_h1_faithful_separated_representative_v1_v1 :
    T_h_4c2d_h1_faithful_separated_representative_v1 := by
  intro ι A _ r hOpen K Z _ _ P
  let chart (i : ι) (x : ↥(P.cap i)) := h4c2dGermQuotientChartV1 r i x.val
  let W : Set (Quotient r) := ⋃ i, Set.range (chart i)
  have hChartO (i : ι) : IsOpenMap (chart i) :=
    (hOpen.comp isOpenMap_sigmaMk).comp (P.cap_open i).isOpenMap_subtype_val
  have hChartC (i : ι) : Continuous (chart i) :=
    (continuous_quotient_mk'.comp continuous_sigmaMk).comp continuous_subtype_val
  have hW : IsOpen W := by
    apply isOpen_iUnion
    intro i
    rw [← Set.image_univ]
    exact hChartO i _ isOpen_univ
  have hK : K ⊆ W := by
    intro z hz
    obtain ⟨i, x, hx⟩ := P.retains z hz
    exact Set.mem_iUnion.mpr ⟨i, x, hx⟩
  have hMem (i : ι) (x : ↥(P.cap i)) : chart i x ∈ W :=
    Set.mem_iUnion.mpr ⟨i, x, rfl⟩
  let π (i : ι) (x : ↥(P.cap i)) : ↥W := ⟨chart i x, hMem i x⟩
  have hπO (i : ι) : IsOpenMap (π i) := (hChartO i).subtype_mk (hMem i)
  have hπC (i : ι) : Continuous (π i) := (hChartC i).subtype_mk (hMem i)
  have hRep : ∀ z : ↥W, ∃ (i : ι) (x : ↥(P.cap i)), π i x = z := by
    intro z
    obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp z.property
    exact ⟨i, x, Subtype.ext hx⟩
  choose pickI pickX hPick using hRep
  let e (z : ↥W) : Z := P.e (pickI z) (pickX z)
  have hPair (i j : ι) (x : ↥(P.cap i)) (y : ↥(P.cap j)) :
      P.e i x = P.e j y ↔ π i x = π j y := by
    rw [P.exact_graph i j x y]
    constructor
    · intro h
      exact Subtype.ext (Quotient.sound h)
    · intro h
      exact Quotient.exact (congrArg Subtype.val h)
  have hExt (i : ι) (x : ↥(P.cap i)) : e (π i x) = P.e i x :=
    (hPair (pickI (π i x)) i (pickX (π i x)) x).2 (hPick (π i x))
  have hInj : Function.Injective e := by
    intro u v h
    exact (hPick u).symm.trans (((hPair (pickI u) (pickI v) (pickX u) (pickX v)).1 h).trans (hPick v))
  have hPre (V : Set Z) :
      e ⁻¹' V = ⋃ i, π i '' (P.e i ⁻¹' V) := by
    ext u
    constructor
    · intro hu
      obtain ⟨i, x, hx⟩ : ∃ (i : ι) (x : ↥(P.cap i)), π i x = u :=
        ⟨pickI u, pickX u, hPick u⟩
      have hxV : P.e i x ∈ V := by
        rw [← hExt i x, hx]
        exact hu
      exact Set.mem_iUnion.mpr ⟨i, x, hxV, hx⟩
    · intro hu
      obtain ⟨i, x, hx, hxU⟩ := Set.mem_iUnion.mp hu
      change e u ∈ V
      rw [← hxU, hExt i x]
      exact hx
  have hCont : Continuous e := by
    apply continuous_def.mpr
    intro V hV
    rw [hPre V]
    exact isOpen_iUnion fun i => hπO i _ (hV.preimage (P.open_embedding i).continuous)
  have hImg (U : Set ↥W) :
      e '' U = ⋃ i, P.e i '' (π i ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨u, hu, hzu⟩
      obtain ⟨i, x, hx⟩ : ∃ (i : ι) (x : ↥(P.cap i)), π i x = u :=
        ⟨pickI u, pickX u, hPick u⟩
      have hxU : π i x ∈ U := hx.symm ▸ hu
      have hxz : P.e i x = z := by
        rw [← hExt i x, hx]
        exact hzu
      exact Set.mem_iUnion.mpr ⟨i, x, hxU, hxz⟩
    · intro hz
      obtain ⟨i, x, hx, hxe⟩ := Set.mem_iUnion.mp hz
      exact ⟨π i x, hx, (hExt i x).trans hxe⟩
  have hEOpen : IsOpenMap e := by
    intro U hU
    rw [hImg U]
    exact isOpen_iUnion fun i => (P.open_embedding i).isOpenMap _ (hU.preimage (hπC i))
  have hEmb := IsOpenEmbedding.of_continuous_injective_isOpenMap hCont hInj hEOpen
  refine ⟨hW, hK, hEmb.isEmbedding.t2Space, e, hEmb, ?_⟩
  intro i x _
  exact hExt i x

end ProjectiveTwistorEinsteinGerms.Cards
end
