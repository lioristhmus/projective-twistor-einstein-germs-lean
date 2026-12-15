module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_center_beta_cover_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_retained_original_operator_root_input_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_beta_cover_v1_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter

private theorem centerRoot {ι α : Type} [Fintype α] {Q : IndependentOperatorTuple ι}
    (old : H4OriginalRootAtEndpointV1 (α := α) Q 0) :
    Thm912ReindexedRootV1 (O := Q) id old old := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  intros
  rfl

set_option maxHeartbeats 1600000 in
/-- Restrict the coverage predicate, leaving all open charts unchanged.
Then specialize the given family cover at the identity on the actual
old fibre, with the root selected only after choosing the windows. -/
theorem S_9_12_center_beta_cover_v1_projective_v1_v1
    (supply : T_9_10_retained_original_operator_root_input_v1_projective_v1)
    (cover : T_9_12_quantized_beta_cover_v1_projective_v1) : T_9_12_center_beta_cover_v1_projective_v1 := by
  intro Can β hCan hBeta k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F K Z
  let B := F.base
  let Y : Set (H1PassivePointV1 k) := {s | s.2 = 0}
  let A : Set (H1PassivePointV1 k × H3ModQ) := {u | u.1.2 = 0}
  have hY : IsClosed Y := isClosed_eq continuous_snd continuous_const
  have hA : IsClosed A := hY.preimage continuous_fst
  have center : B.pointCore ∩ Y = Z := by
    apply Set.Subset.antisymm
    · intro s hs
      have hp : s.1 ∈ Prod.fst '' B.pointCore := ⟨s, hs.1, rfl⟩
      rw [B.pointCore_params] at hp
      exact ⟨hp, hs.2⟩
    · rintro ⟨p,x⟩ ⟨hp,hx⟩
      change x = 0 at hx
      subst x
      exact ⟨B.pointCore_center p hp, rfl⟩
  let atlas : H1SlitProjectiveCalibrationAtlasV1 (α := α)
      (fun s : H1PassivePointV1 k => O s.1.1 s.1.2) Prod.snd
      (fun s i q => (s,q) ∈ B.labelledCore i ∩ A) :=
    { B.rootAtlas with
      cover := fun s i q h => B.rootAtlas.cover s i q h.1 }
  let B₀ : H1BoundedIndependentFamilyV2 (α := α) (β := γ) a Tin R D L O Z :=
    { B with
      pointCore := B.pointCore ∩ Y
      pointCore_compact := B.pointCore_compact.inter_right hY
      pointCore_subset := fun _ h => B.pointCore_subset h.1
      pointCore_sites := center.ge
      pointCore_center := fun p hp => ⟨B.pointCore_center p hp, rfl⟩
      pointCore_params := by
        apply Set.Subset.antisymm
        · rintro _ ⟨s,hs,rfl⟩
          exact (show s ∈ Z from center.le hs).1
        · intro p hp
          exact ⟨(p,0), ⟨B.pointCore_center p hp, rfl⟩, rfl⟩
      labelledCore := fun i => B.labelledCore i ∩ A
      labelledCore_compact := fun i => (B.labelledCore_compact i).inter_right hA
      labelledCore_actual := by
        intro i u hu
        obtain ⟨hs,hq⟩ := B.labelledCore_actual i u hu.1
        exact ⟨⟨hs,hu.2⟩,hq⟩
      incidence_margin := by
        obtain ⟨m,hm,h⟩ := B.incidence_margin
        exact ⟨m,hm,fun i u hu => h i u hu.1⟩
      whole_sky := by
        intro s hs l m q
        obtain ⟨i,v,hv,hi⟩ := B.whole_sky s hs.1 l m q
        exact ⟨i,v,hv,hi,hs.2⟩
      rootAtlas := atlas
      rootCore := fun c => B.rootCore c ∩ A
      rootCore_compact := fun c => (B.rootCore_compact c).inter_right hA
      rootCore_actual := by
        intro c u hu
        obtain ⟨hl,hX⟩ := B.rootCore_actual c hu.1
        exact ⟨⟨hl,hu.2⟩,hX⟩
      rootCore_covers := by
        intro i u hu
        obtain ⟨c,hi,hc⟩ := B.rootCore_covers i u hu.1
        exact ⟨c,hi,hc,hu.2⟩
      coneVector_margins := by
        obtain ⟨lo,hi,hlo,hhi,h⟩ := B.coneVector_margins
        exact ⟨lo,hi,hlo,hhi,fun s hs => h s hs.1⟩
      root_margins := by
        obtain ⟨lo,hi,hlo,hhi,h⟩ := B.root_margins
        exact ⟨lo,hi,hlo,hhi,fun c u hu => h c u hu.1⟩
      overlap_cover := fun i j s q hi hj => B.overlap_cover i j s q hi.1 hj.1 }
  let F₀ : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O Z :=
    { F with
      base := B₀
      skyParent_core := fun _ hs => F.skyParent_core hs.1 }
  obtain ⟨N,W,hw⟩ := cover Can β hCan hBeta F₀
  refine ⟨F₀,N,W,center,rfl,fun _ => rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => HEq.rfl,hw,?_,?_⟩
  · intro s hs
    have hx : s.2 = 0 := hs.2
    have hQ := B.fibre s.1 (B.pointParent_subset (B.pointCore_subset hs.1)).1
    let e := ContinuousLinearEquiv.refl ℂ MPt
    have he : thm912MarkInV1 s.2 e = id := by
      funext z
      simp [thm912MarkInV1,hx,e]
    refine ⟨e, ?_⟩
    rw [he]
    exact ⟨hx.symm,hQ⟩
  intro p hp s Q Λ
  obtain ⟨_,hQ,_,r,hr,_⟩ := supply B p hp
  refine ⟨hQ,⟨r,hr⟩,?_⟩
  intro old
  have hs : s ∈ F₀.base.pointCore := F₀.base.pointCore_center p hp
  refine ⟨Iff.rfl,centerRoot old,hs,?_⟩
  intro l m z
  obtain ⟨i,c,q,j,hi,hl,hc,hd,hwi,hpatch,hang,hpt⟩ := hw.sky s hs l m z
  exact ⟨i,c,q,j,hi,hl,hc,hd,hwi,hpatch,hang,hpt,
    hpt.beta id id rfl rfl analyticAt_id (Eventually.of_forall fun _ => rfl) old hQ⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
