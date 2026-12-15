module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

theorem S_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1_v1
    (hActual : T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1) :
    T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P_sky hRel Ω hΩ hΩF
  let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
  obtain ⟨r, hrOpen, hrExact, -⟩ := hActual F hRel Ω hΩ hΩF
  refine ⟨r, hrOpen, hrExact, ?_⟩
  intro Kc Kr realRay hSkyParent hParam
  let S := h4c2dRetainedSkyInputsV1 Kc Kr realRay
  let old (u : ↥S) : ι × P9Pt := h4c2dRetainedSkyReadV1 O u.val
  have hPt (u : ↥S) : u.val.1 ∈ Kc ∪ Kr := by
    rcases u.property with hc | ⟨hr, _⟩
    · exact Or.inl hc
    · exact Or.inr hr
  have hp (u : ↥S) : u.val.1.1 ∈ Ω :=
    hParam ⟨u.val.1, hPt u, rfl⟩
  have hAt (u : ↥S) :
      IsHoloAtlas 5 (O u.val.1.1.1 u.val.1.1.2).UY
        (O u.val.1.1.1 u.val.1.1.2).OY (O u.val.1.1.1 u.val.1.1.2).phiY :=
    (F.base.fibre u.val.1.1 (F.param_subset (hΩF (hp u)))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSameSelf (u : ↥S) :
      AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY (O u.val.1.1.1 u.val.1.1.2).phiY
        (old u) (old u) := by
    have hsky := F.sky_at u.val.1 (hSkyParent (hPt u))
    exact hsky.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2 u.val.2.1 u.val.2.2.1 u.val.2.2.2
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  let xQ (u : ↥S) : A (old u).1 :=
    ⟨(u.val.1.1, (old u).2), hp u,
      ((hAt u).2.1 (old u).1 (old u).1).2 (hSameSelf u).1⟩
  let q (u : ↥S) : Quotient r := h4c2dGermQuotientChartV1 r (old u).1 (xQ u)
  have hQExact (u v : ↥S) :
      q u = q v ↔ u.val.1.1 = v.val.1.1 ∧
        AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY (O u.val.1.1.1 u.val.1.1.2).phiY
          (old u) (old v) := by
    constructor
    · intro h
      exact (hrExact (old u).1 (old v).1 (xQ u) (xQ v)).mp (Quotient.exact h)
    · intro h
      exact Quotient.sound ((hrExact (old u).1 (old v).1 (xQ u) (xQ v)).mpr h)
  refine ⟨q, ?_, hQExact, ?_, ?_⟩
  · intro u
    exact ⟨(xQ u).property, rfl⟩
  · intro s a b a' b' z z' hu hv
    let u : ↥S := ⟨(s, a, b, z), hu⟩
    let v : ↥S := ⟨(s, a', b', z'), hv⟩
    have hsky := F.sky_at s (hSkyParent (hPt u))
    change q u = q v ↔ P1P1Same a b z a' b' z'
    constructor
    · intro h
      exact hsky.2.1.1 a b z a' b' z' ((hQExact u v).mp h).2
    · intro h
      exact (hQExact u v).mpr ⟨rfl, hsky.1 a b z a' b' z' h⟩
  · intro W _ _ hKeep
    let B : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
    refine ⟨?_, ?_⟩
    · intro u i y hRep
      let O_u := O u.val.1.1.1 u.val.1.1.2
      have hSource : (old u).2 ∈ O_u.OY (old u).1 i := hRep.1
      have hφ : O_u.phiY (old u).1 i (old u).2 = y := hRep.2
      have hTarget : O_u.phiY (old u).1 i (old u).2 ∈ O_u.OY i (old u).1 :=
        (hAt u).2.2.2.2.1 (old u).1 i hSource
      have hyO : y ∈ O_u.OY i (old u).1 :=
        Eq.mp (congrArg (fun z : P9Pt => z ∈ O_u.OY i (old u).1) hφ) hTarget
      have hyU : y ∈ O_u.UY i :=
        ((hAt u).2.1 i (old u).1).2 hyO
      let yA : A i := ⟨(u.val.1.1, y), hp u, hyU⟩
      have hOldQ : q u = h4c2dGermQuotientChartV1 r i yA :=
        Quotient.sound ((hrExact (old u).1 i (xQ u) yA).mpr ⟨rfl, hSource, hφ⟩)
      have hyW : h4c2dGermQuotientChartV1 r i yA ∈ W :=
        Eq.mp (congrArg (fun z : Quotient r => z ∈ W) hOldQ) (hKeep u)
      let yB : B i := ⟨yA, hyW⟩
      exact ⟨⟨yA.property, hyW⟩, yB, rfl, Subtype.ext hOldQ.symm⟩
    · intro u v
      exact ⟨fun h => (hQExact u v).mp (congrArg Subtype.val h),
        fun h => Subtype.ext ((hQExact u v).mpr h)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
