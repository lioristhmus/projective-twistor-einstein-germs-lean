module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_faithful_separated_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_original_coordinates_supply_faithful_germ_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Topology

/-- The exact graph fixes the setoid, so its quotient projection is open.
The faithful caps give an open Hausdorff neighborhood in this very quotient.
Pull it back along the two literal chart maps even when the caps used other
labels to cover these classes. Conversely restrict to the separated open
representative constructed from pairwise separation. -/
theorem S_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1_v1
    (hSky : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hOld : T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1)
    (hFaithful : T_h_4c2d_h1_faithful_separated_representative_v1)
    (hFull : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (hSupply : T_h_4c2d_original_coordinates_supply_faithful_germ_v1) :
    T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F A S
  constructor
  · rintro ⟨r,q,hr,hq,Z,tZ,hZ,⟨G⟩⟩
    have hOpen : IsOpenMap (Quotient.mk r) := by
      obtain ⟨_,_,_,_,hCoord,_⟩ := hSky a Tin R D L O sites F
      obtain ⟨r₀,hO,hr₀,_⟩ := hOld F hCoord F.param F.param_open (Set.Subset.refl _)
      have he : r₀ = r := by
        apply Setoid.ext
        rintro ⟨i,x⟩ ⟨j,y⟩
        exact (hr₀ i j x y).trans (hr i j x y).symm
      rw [← he]
      exact hO
    let W : Set (Quotient r) :=
      ⋃ i, Set.range (fun x : ↥(G.cap i) => h4c2dGermQuotientChartV1 r i x.val)
    obtain ⟨hW,hKeep,hT,_⟩ := hFaithful r hOpen (Set.range q) G
    let : T2Space ↥W := hT
    let w (u : ↥S) : ↥W := ⟨q u,hKeep ⟨u,rfl⟩⟩
    have hc (i : ι) : Continuous (h4c2dGermQuotientChartV1 r i) :=
      continuous_quotient_mk'.comp continuous_sigmaMk
    unfold IsH1SeparatedAtRetainedIncidenceV1Projective
    intro _ _ u v a₁ a₂ P _ hn hu hv
    let x : A a₁.1 := ⟨(u.val.1.1,a₁.2),hu⟩
    let y : A a₂.1 := ⟨(v.val.1.1,a₂.2),hv⟩
    have hqu : q u = h4c2dGermQuotientChartV1 r a₁.1 x := (hq u).choose_spec
    have hqv : q v = h4c2dGermQuotientChartV1 r a₂.1 y := (hq v).choose_spec
    have hne : w u ≠ w v := by
      intro he
      have he' : q u = q v := congrArg Subtype.val he
      rw [hqu,hqv] at he'
      exact hn ((hr a₁.1 a₂.1 x y).mp (Quotient.exact he')).2
    obtain ⟨U₁,U₂,hU₁,hU₂,hu',hv',hd⟩ := t2_separation hne
    have hdis := Set.disjoint_image_of_injective Subtype.val_injective hd
    refine ⟨_,_,(hW.isOpenMap_subtype_val U₁ hU₁).preimage (hc a₁.1),
      (hW.isOpenMap_subtype_val U₂ hU₂).preimage (hc a₂.1),
      ⟨w u,hu',hqu⟩,⟨w v,hv',hqv⟩,?_⟩
    intro x' hx y' hy hp _ hs
    have e : h4c2dGermQuotientChartV1 r a₁.1 x' =
        h4c2dGermQuotientChartV1 r a₂.1 y' :=
      Quotient.sound ((hr a₁.1 a₂.1 x' y').mpr ⟨hp,hs⟩)
    exact Set.disjoint_left.mp hdis hx (e.symm ▸
      (show h4c2dGermQuotientChartV1 r a₂.1 y' ∈ Subtype.val '' U₂ from hy))
  · intro hSep
    obtain ⟨r,q,_,_,hr,_,_,_,hq,W,_,keep,hT,H,_,_,hGraph,hCover,_⟩ := hFull F hSep
    let : T2Space ↥W := hT
    refine ⟨r,q,hr,hq,↥W,inferInstance,hT,hSupply r (Set.range q)
      H.chart H.cap H.coord H.chart_open H.cap_open ?_ ?_⟩
    · intro i j x y
      exact (H.same i j x y).trans (hr i j (H.coord i x).val (H.coord j y).val).symm
    · rintro _ ⟨u,rfl⟩
      let w : ↥W := ⟨q u,keep u⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hCover w)
      let x : ↥(H.chart i) := ⟨w,hi⟩
      refine ⟨i,x,?_⟩
      rw [← hGraph i (H.coord i x),(H.coord i).symm_apply_apply]

end ProjectiveTwistorEinsteinGerms.Cards
