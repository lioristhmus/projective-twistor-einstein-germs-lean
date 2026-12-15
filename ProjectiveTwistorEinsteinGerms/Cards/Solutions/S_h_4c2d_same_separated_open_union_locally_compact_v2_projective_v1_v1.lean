module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Topology
open scoped Topology

theorem S_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1_v1 : T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1 := by
  intro k ι V E U C α β Z _ _ _ _ _ _ _ _ _ a Tin R D L O sites F Ω Kc Kr realRay S hΩ hΩF
  have hOld (i : ι) : IsOpen (h4c2dActualGermChartV1 O Ω i) := by
    let Z₀ : Set (H1PassiveParameterV1 k × P9Pt) :=
      h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2)) i i
    have hEq : h4c2dActualGermChartV1 O Ω i = Z₀ ∩ (Ω ×ˢ univ) := by
      ext y
      have hDiag (hp : y.1 ∈ Ω) : (O y.1.1 y.1.2).OY i i = (O y.1.1 y.1.2).UY i :=
        by
          have hc : IsCalibratedAffineObject (L y.1.1 y.1.2)
              (opToCalibratedAffine (O y.1.1 y.1.2)) :=
            (F.base.fibre y.1 (F.param_subset (hΩF hp))).2.2.2.2.2.2.2.2.2.2.2.2.1
          have ha : IsHoloAtlas 5 (O y.1.1 y.1.2).UY (O y.1.1 y.1.2).OY
              (O y.1.1 y.1.2).phiY := hc.1.1
          exact (ha.2.2.1 i).1
      constructor
      · intro h
        change y.1 ∈ Ω ∧ y.2 ∈ (O y.1.1 y.1.2).UY i at h
        have hy : y.2 ∈ (O y.1.1 y.1.2).OY i i := by
          rw [hDiag h.1]
          exact h.2
        exact ⟨⟨hΩF h.1,hy⟩,⟨h.1,mem_univ _⟩⟩
      · intro h
        have hp : y.1 ∈ Ω := h.2.1
        have hy : y.2 ∈ (O y.1.1 y.1.2).OY i i := h.1.2
        exact ⟨hp,hDiag hp ▸ hy⟩
    rw [hEq]
    exact (S.sky.overlap_open i i).inter (hΩ.prod isOpen_univ)
  refine ⟨hOld,?_⟩
  let W : Set Z := ⋃ i, S.chart i
  have hW : IsOpen W := isOpen_iUnion S.chart_open
  have hLoc (i : ι) : LocallyCompactSpace (S.chart i) := by
    have hA := (hOld i).locallyCompactSpace
    have hCap := @IsOpen.locallyCompactSpace _ _ hA _ (S.cap_open i)
    exact @Topology.IsOpenEmbedding.locallyCompactSpace _ _ _ _ hCap _ (S.coord i).isOpenEmbedding
  change LocallyCompactSpace W
  constructor
  intro x N hN
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
  let f : S.chart i → W := fun y => ⟨y.val, mem_iUnion.mpr ⟨i,y.property⟩⟩
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f hW.isOpenEmbedding_subtypeVal
      (S.chart_open i).isOpenEmbedding_subtypeVal
  let x₀ : S.chart i := ⟨x.val,hi⟩
  have hx : f x₀ = x := Subtype.ext rfl
  have hn : f ⁻¹' N ∈ 𝓝 x₀ := hf.continuous.continuousAt (hx.symm ▸ hN)
  obtain ⟨K,hK,hSub,hComp⟩ := @local_compact_nhds _ _ (hLoc i) _ _ hn
  have hImg : f '' K ∈ 𝓝 (f x₀) := hf.isOpenMap.image_mem_nhds hK
  exact ⟨f '' K,hx ▸ hImg,image_subset_iff.2 hSub,hComp.image hf.continuous⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
