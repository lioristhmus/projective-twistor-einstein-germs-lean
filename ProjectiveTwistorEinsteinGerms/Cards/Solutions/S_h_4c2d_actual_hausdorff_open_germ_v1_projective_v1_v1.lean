module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_hausdorff_open_germ_restriction_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_relative_exact_open_projection_v1.
section

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

/-- The actual moving contact coordinate domains and transitions of the relative
H1 family form an exact equivalence relation with open projection on every open
restriction of the parameter window. No moving-limit or separation premise. -/
private def T_h_4c2d_relative_exact_open_projection_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    ∀ {P_sky : Set (H1PassivePointV1 k)},
    H1RelativeContactSkyCoordinatesV1 F.param P_sky
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
    ∀ (Ω : Set (H1PassiveParameterV1 k)), IsOpen Ω → Ω ⊆ F.param →
    let A : ι → Type := fun i => {x : H1PassiveParameterV1 k × P9Pt //
      x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).UY i}
    ∃ (r : Setoid (Sigma A)),
      IsOpenMap (Quotient.mk r) ∧
      ∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧
          x.val.2 ∈ (O x.val.1.1 x.val.1.2).OY i j ∧
          (O x.val.1.1 x.val.1.2).phiY i j x.val.2 = y.val.2
end

-- Proof adapted from S_h_4c2d_relative_exact_open_projection_v1_v1.
section

namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped Topology

private theorem S_h_4c2d_relative_exact_open_projection_v1_projective_v1_v1 :
    T_h_4c2d_relative_exact_open_projection_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P_sky hRel Ω hΩ hSub
  let P := H1PassiveParameterV1 k
  let X := P × P9Pt
  let chart (i : ι) : Set X := {x | x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).UY i}
  let ov (i j : ι) : Set X := {x | x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).OY i j}
  let tr (i j : ι) (x : X) : X := (x.1, (O x.1.1 x.1.2).phiY i j x.2)
  let A (i : ι) := ↥(chart i)
  change ∃ r : Setoid (Sigma A), IsOpenMap (Quotient.mk r) ∧
    ∀ i j (x : A i) (y : A j), r.r (Sigma.mk i x) (Sigma.mk j y) ↔
      x.val.1 = y.val.1 ∧ x.val.2 ∈ (O x.val.1.1 x.val.1.2).OY i j ∧
        (O x.val.1.1 x.val.1.2).phiY i j x.val.2 = y.val.2
  have hAt (p : P) (hp : p ∈ Ω) :
      IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
    (F.base.fibre p (F.param_subset (hSub hp))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hov (i j : ι) : IsOpen (ov i j) := by
    have hEq : ov i j =
        (Prod.fst ⁻¹' Ω) ∩
          h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2)) i j := by
      ext x
      change (x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).OY i j) ↔
        (x.1 ∈ Ω ∧ x.1 ∈ F.param ∧ x.2 ∈ (O x.1.1 x.1.2).OY i j)
      exact ⟨fun h => ⟨h.1, hSub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [hEq]
    exact (hΩ.preimage continuous_fst).inter (hRel.overlap_open i j)
  have hchart (i : ι) : IsOpen (chart i) := by
    convert hov i i using 1
    ext x
    change (x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).UY i) ↔
      (x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).OY i i)
    constructor
    · rintro ⟨hp, hx⟩
      refine ⟨hp, ?_⟩
      rw [((hAt _ hp).2.2.1 i).1]
      exact hx
    · rintro ⟨hp, hx⟩
      exact ⟨hp, ((hAt _ hp).2.1 i i).2 hx⟩
  have hcont (i j : ι) (x : X) (hx : x ∈ ov i j) : ContinuousAt (tr i j) x :=
    continuous_fst.continuousAt.prodMk
      ((F.transition_an i j x ⟨hSub hx.1, hx.2⟩).continuousAt)
  let rel (u v : Sigma A) : Prop :=
    u.2.val.1 = v.2.val.1 ∧ u.2.val.2 ∈ (O u.2.val.1.1 u.2.val.1.2).OY u.1 v.1 ∧
      (O u.2.val.1.1 u.2.val.1.2).phiY u.1 v.1 u.2.val.2 = v.2.val.2
  have hRefl : ∀ x : Sigma A, rel x x := by
    rintro ⟨i, ⟨⟨p, u⟩, hp, hu⟩⟩
    change p = p ∧ u ∈ (O p.1 p.2).OY i i ∧ (O p.1 p.2).phiY i i u = u
    refine ⟨rfl, ?_, ((hAt p hp).2.2.1 i).2 u hu⟩
    rw [((hAt p hp).2.2.1 i).1]
    exact hu
  have hSymm : ∀ {x y : Sigma A}, rel x y → rel y x := by
    rintro ⟨i, ⟨⟨p, u⟩, hp, hu⟩⟩ ⟨j, ⟨⟨q, v⟩, hq, hv⟩⟩ h
    change p = q ∧ u ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j u = v at h
    change q = p ∧ v ∈ (O q.1 q.2).OY j i ∧ (O q.1 q.2).phiY j i v = u
    obtain ⟨rfl, huv, rfl⟩ := h
    exact ⟨rfl, (hAt p hp).2.2.2.2.1 i j huv, (hAt p hp).2.2.2.2.2.1 i j u huv⟩
  have hTrans : ∀ {x y z : Sigma A}, rel x y → rel y z → rel x z := by
    rintro ⟨i, ⟨⟨p, u⟩, hp, hu⟩⟩ ⟨j, ⟨⟨q, v⟩, hq, hv⟩⟩
      ⟨l, ⟨⟨s, w⟩, hs, hw⟩⟩ h₁ h₂
    change p = q ∧ u ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j u = v at h₁
    change q = s ∧ v ∈ (O q.1 q.2).OY j l ∧ (O q.1 q.2).phiY j l v = w at h₂
    change p = s ∧ u ∈ (O p.1 p.2).OY i l ∧ (O p.1 p.2).phiY i l u = w
    obtain ⟨rfl, huv, rfl⟩ := h₁
    obtain ⟨rfl, hvw, rfl⟩ := h₂
    exact ⟨rfl, ((hAt p hp).2.2.2.2.2.2.1 i j l u huv hvw).1,
      ((hAt p hp).2.2.2.2.2.2.1 i j l u huv hvw).2.symm⟩
  let r : Setoid (Sigma A) :=
    ⟨rel, ⟨fun x => hRefl x, fun h => hSymm h, fun h₁ h₂ => hTrans h₁ h₂⟩⟩
  refine ⟨r, ?_, fun i j x y => Iff.rfl⟩
  intro S hS
  let f := Quotient.mk r
  change IsOpen (f '' S)
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  intro j
  rw [isOpen_iff_mem_nhds]
  intro y hy
  change f (Sigma.mk j y) ∈ f '' S at hy
  obtain ⟨⟨i, x⟩, hx, heq⟩ := hy
  have hji : rel (Sigma.mk j y) (Sigma.mk i x) := Quotient.exact heq.symm
  have hyov : y.val ∈ ov j i := ⟨y.property.1, hji.2.1⟩
  have hty : tr j i y.val = x.val := Prod.ext hji.1 hji.2.2
  let S_i : Set X := Subtype.val '' (Sigma.mk i ⁻¹' S : Set (A i))
  have hSi : IsOpen S_i :=
    (hchart i).isOpenMap_subtype_val _ (hS.preimage continuous_sigmaMk)
  have hNear : ∀ᶠ z : A j in 𝓝 y, tr j i z.val ∈ S_i :=
    ((hcont j i y.val hyov).comp continuous_subtype_val.continuousAt).eventually
      (hSi.mem_nhds (show tr j i y.val ∈ S_i by
        rw [hty]
        exact ⟨x, hx, rfl⟩))
  have hOvNear : ∀ᶠ z : A j in 𝓝 y, z.val ∈ ov j i :=
    ((hov j i).preimage continuous_subtype_val).mem_nhds hyov
  filter_upwards [hNear, hOvNear] with z hz hzov
  obtain ⟨w, hw, hwval⟩ := hz
  have hzw : rel (Sigma.mk j z) (Sigma.mk i w) :=
    ⟨(congrArg Prod.fst hwval).symm, hzov.2, (congrArg Prod.snd hwval).symm⟩
  exact ⟨Sigma.mk i w, hw, Quotient.sound (hSymm hzw)⟩


end ProjectiveStep0
end

-- Proof adapted from S_h_4c2d_actual_hausdorff_open_germ_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

private theorem S_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1_v1
    (hQuot : T_h_4c2d_relative_exact_open_projection_v1_projective_v1)
    (hRestrict : T_h_4c2d_hausdorff_open_germ_restriction_v1) :
    T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P_sky hRel Ω hΩ hΩF
  let P := H1PassiveParameterV1 k
  let X := P × P9Pt
  let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
  let oldOverlap (i j : ι) : Set X := {x | x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).OY i j}
  obtain ⟨r, hrOpen, hrExact⟩ := hQuot F hRel Ω hΩ hΩF
  refine ⟨r, hrOpen, hrExact, ?_⟩
  intro W hW hT2
  let B : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
  have hAt (p : P) (hp : p ∈ Ω) :
      IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
    (F.base.fibre p (F.param_subset (hΩF hp))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hrDiag (i : ι) (x y : A i) (h : r.r (Sigma.mk i x) (Sigma.mk i y)) : x = y := by
    obtain ⟨hp, _, hφ⟩ := (hrExact i i x y).mp h
    have hId := ((hAt x.val.1 x.property.1).2.2.1 i).2 x.val.2 x.property.2
    exact Subtype.ext (Prod.ext hp (hId.symm.trans hφ))
  obtain ⟨hEmb, hCov, hEq, hClosed⟩ := hRestrict ι A r hrOpen hrDiag W hW hT2
  have hOldOpen (i j : ι) : IsOpen (oldOverlap i j) := by
    have he :
        oldOverlap i j = (Prod.fst ⁻¹' Ω) ∩
          h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2)) i j := by
      ext x
      change (x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).OY i j) ↔
        (x.1 ∈ Ω ∧ x.1 ∈ F.param ∧ x.2 ∈ (O x.1.1 x.1.2).OY i j)
      exact ⟨fun h => ⟨h.1, hΩF h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [he]
    exact (hΩ.preimage continuous_fst).inter (hRel.overlap_open i j)
  have hChartOpen (i : ι) : IsOpen (h4c2dActualGermChartV1 O Ω i) := by
    convert hOldOpen i i using 1
    ext x
    change (x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).UY i) ↔
      (x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).OY i i)
    constructor
    · rintro ⟨hp, hx⟩
      refine ⟨hp, ?_⟩
      rw [((hAt _ hp).2.2.1 i).1]
      exact hx
    · rintro ⟨hp, hx⟩
      exact ⟨hp, ((hAt _ hp).2.1 i i).2 hx⟩
  have hCapOpen (i : ι) : IsOpen (h4c2dActualGermCapV1 O Ω r W i) := by
    have he :
        h4c2dActualGermCapV1 O Ω r W i =
          (Subtype.val : A i → X) '' h4c2dGermRestrictedLocusV1 r W i := by
      ext x
      constructor
      · rintro ⟨hx, hz⟩
        exact ⟨⟨x, hx⟩, hz, rfl⟩
      · rintro ⟨⟨x, hx⟩, hz, rfl⟩
        exact ⟨hx, hz⟩
    rw [he]
    exact (hChartOpen i).isOpenMap_subtype_val _ (hEmb i).1
  have hStepCont (i j : ι) : ContinuousOn (h4c2dActualGermStepV1 O i j) (oldOverlap i j) := by
    intro x hx
    exact (continuous_fst.continuousAt.prodMk
      ((F.transition_an i j x ⟨hΩF hx.1, hx.2⟩).continuousAt)).continuousWithinAt
  have hOverlapOpen (i j : ι) : IsOpen (h4c2dActualGermOverlapV1 O Ω r W i j) := by
    have he :
        h4c2dActualGermOverlapV1 O Ω r W i j =
          h4c2dActualGermCapV1 O Ω r W i ∩
            (oldOverlap i j ∩ (h4c2dActualGermStepV1 O i j) ⁻¹'
              h4c2dActualGermCapV1 O Ω r W j) := by
      ext x
      constructor
      · rintro ⟨hxi, hO, hxj⟩
        rcases hxi with ⟨hx, hz⟩
        exact ⟨⟨hx, hz⟩, ⟨hx.1, hO⟩, hxj⟩
      · rintro ⟨hxi, hO, hxj⟩
        exact ⟨hxi, hO.2, hxj⟩
    rw [he]
    exact (hCapOpen i).inter ((hStepCont i j).isOpen_inter_preimage (hOldOpen i j) (hCapOpen j))
  have hInCap (i : ι) (x : B i) : x.val.val ∈ h4c2dActualGermCapV1 O Ω r W i :=
    ⟨x.val.property, x.property⟩
  have hCapRange (i : ι) :
      Set.range (fun x : B i => x.val.val) = h4c2dActualGermCapV1 O Ω r W i := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact hInCap i z
    · rintro ⟨hx, hV⟩
      exact ⟨⟨⟨x, hx⟩, hV⟩, rfl⟩
  have hGraph (i j : ι) (x : B i) (y : B j) :
      h4c2dGermRestrictedChartV1 r W i x = h4c2dGermRestrictedChartV1 r W j y ↔
        x.val.val ∈ h4c2dActualGermOverlapV1 O Ω r W i j ∧
          h4c2dActualGermStepV1 O i j x.val.val = y.val.val := by
    constructor
    · intro h
      obtain ⟨hp, hO, hφ⟩ := (hrExact i j x.val y.val).mp ((hEq i j x y).mp h)
      have ht : h4c2dActualGermStepV1 O i j x.val.val = y.val.val := Prod.ext hp hφ
      have hTarget : h4c2dActualGermStepV1 O i j x.val.val ∈ h4c2dActualGermCapV1 O Ω r W j :=
        Eq.mpr (congrArg (fun z : X => z ∈ h4c2dActualGermCapV1 O Ω r W j) ht) (hInCap j y)
      exact ⟨⟨hInCap i x, hO, hTarget⟩, ht⟩
    · rintro ⟨hO, ht⟩
      have hp := congrArg (fun z : X => z.1) ht
      have hφ := congrArg (fun z : X => z.2) ht
      change x.val.val.1 = y.val.val.1 at hp
      change (O x.val.val.1.1 x.val.val.1.2).phiY i j x.val.val.2 = y.val.val.2 at hφ
      exact (hEq i j x y).mpr ((hrExact i j x.val y.val).mpr ⟨hp, hO.2.1, hφ⟩)
  refine ⟨fun i => ⟨hCapOpen i, (hEmb i).2⟩, hCapRange, hCov, hOverlapOpen, hGraph, ?_⟩
  intro i j
  have he :
      {w : B i × B j | w.1.val.val ∈ h4c2dActualGermOverlapV1 O Ω r W i j ∧
          h4c2dActualGermStepV1 O i j w.1.val.val = w.2.val.val} =
        {w : B i × B j | r.r (Sigma.mk i w.1.val) (Sigma.mk j w.2.val)} :=
    Set.ext fun w => (hGraph i j w.1 w.2).symm.trans (hEq i j w.1 w.2)
  have hOriginal : IsClosed {w : B i × B j | r.r (Sigma.mk i w.1.val) (Sigma.mk j w.2.val)} :=
    hClosed i j
  exact Eq.mpr (congrArg (fun s : Set (B i × B j) => IsClosed s) he) hOriginal


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1_v1
    (arg0 : T_h_4c2d_hausdorff_open_germ_restriction_v1) :
    T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1 := by
  have aux0 : T_h_4c2d_relative_exact_open_projection_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_relative_exact_open_projection_v1_projective_v1_v1
  exact @ProjectiveStep1.S_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1_v1 (@aux0) (@arg0)

end ProjectiveTwistorEinsteinGerms.Cards
end
