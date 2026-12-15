module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_window_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_beta_alpha_v1_projective_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- Eliminate the change of endpoint before comparing the two atlases.
private lemma sameRootAtlas {ι α : Type} [Fintype α] {A : IndependentOperatorTuple ι}
    {x : MPt} {P : MPt → MPt} (hp : P 0 = x)
    {old : H4OriginalRootAtEndpointV1 (α := α) A x}
    {root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 A P) 0}
    (hr : ∃ o : H4OriginalRootAtEndpointV1 (α := α) A (P 0),
      HEq old o ∧ Thm912ReindexedRootV1 P o root) :
    root.atlas.index = old.atlas.index ∧ root.atlas.X = old.atlas.X ∧
    root.atlas.V = old.atlas.V ∧ root.atlas.standard = old.atlas.standard := by
  subst x
  obtain ⟨o,he,h⟩ := hr
  have eo := eq_of_heq he
  subst o
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

set_option maxHeartbeats 1800000 in
/-- Restrict the old standard frame along the transported root. The
section law on the whole window recovers the angle and the coordinate
ratios. Its height-one phase is precisely the input to the selected
leg, which then supplies a common reading for all nonzero heights. -/
theorem S_9_12_realized_window_v1_projective_v1_v1
    (realize : T_9_12_realized_beta_alpha_v1_projective_v1) : T_9_12_realized_window_v1_projective_v1 := by
  intro Can β shared k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F N W cover
    s Λ P R' hL hp hr ha right
  subst Λ
  intro A Q old root hQ keep reindex sky p B M d point reads
  obtain ⟨hi,hX,hV,hstd⟩ := sameRootAtlas hp reindex
  obtain ⟨idx,base,angle,std,_⟩ := keep
  have atlas (c : α) : root.atlas.index c = F.base.rootAtlas.index c ∧
      (0 ∈ root.atlas.X c ↔ s ∈ F.base.rootAtlas.X c) ∧
      root.atlas.V c = F.base.rootAtlas.V c ∧
      root.atlas.standard c 0 = F.base.rootAtlas.standard c s := by
    rw [hi,hX,hV,hstd]
    exact ⟨idx c,base c 0,angle c,std c 0⟩
  have qact : Q.modAct 0 = A.modAct s.2 := congrArg A.modAct hp
  have qdom : Q.modDom 0 = A.modDom s.2 := congrArg A.modDom hp
  have qtau : Q.tauMod 0 = A.tauMod s.2 := congrArg A.tauMod hp
  have unpack : thm912UnpackPointV1 k p = s := (thm912UnpackPointV1 k).apply_symm_apply s
  have allPoints (c : α) (q : H3ModQ) (j : Fin (N c))
      (hd : (s,q) ∈ thm912WindowDomainV1 (W c j)) : point c q j := by
    let w := W c j
    let y := thm912WindowRayV1 w s q
    have valid := cover.valid c j
    have atq := valid.atPoint s q hd
    have sec : (W c j).S (p,y) = (s.2,q 0,q 1) := atq.sectionEq
    have vec : (![q 0,q 1] : H3ModQ) = q := by
      funext l
      fin_cases l <;> rfl
    obtain ⟨_,_,_,hs,hq,_,_,hne,coord,_⟩ := valid.original (p,y) atq.old
    simp only [sec,unpack,vec] at hs hq hne coord
    obtain ⟨hidx,hbase,hangle,hstandard⟩ := atlas c
    have ray : h912LegCoordV1 Q w.i (q 0,q 1) = y := by
      change atlasCoord A.phiY (A.Q (P 0) (A.modPatch w.i).1 (A.modPatch w.i).2
        (q 0,q 1)) w.i = y
      rw [hp,show A.modPatch w.i = w.patch from atq.patch]
      exact (valid.rayEq s.1 (s.2,q 0,q 1)).symm
    refine ⟨hidx.trans valid.label.symm,hbase.mpr hs,hangle.symm ▸ hq,atq.patch,ray,
      ?_,?_,atq,atq.beta P R' hp hr ha right root hQ,?_⟩
    · rw [hstandard]
      exact hne
    · intro l
      rw [hstandard,qact,valid.label]
      exact coord l
    · intro t ht
      rw [ray,qdom]
      exact atq.scales t ht
  have liftLeg : ∀ {κ δ : Type} [Fintype δ] {I : IndependentOperatorTuple κ}
      {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
      {target : H4OriginalRootAtEndpointV1 (α := δ) I 0}
      (leg : J6eFixedMarkLegData (L s.1.1 s.1.2) Q I),
      h912DirectedLegAtV1 (L s.1.1 s.1.2) Q I h g root target leg → reads leg := by
    intro κ δ _ I h g target leg directed
    obtain ⟨_,_,_,_,h0,g0,_,_,_,_,n,R₁,R₂,outer,mid,X,Z,U₁,U₂,UR,US,TR,TS,
      refR,refS,_,_,_,_,units,isoR,isoS,_,_,_,_,angles⟩ := directed
    refine ⟨h0,g0,n,R₁,R₂,outer,mid,X,Z,U₁,U₂,UR,US,TR,TS,refR,refS,isoR,isoS,units,?_⟩
    intro l m z
    obtain ⟨r,t,u,v,hu,labR,labS,phase,fw,bw,diagR,diagS,_,sources,_⟩ := angles l m z
    refine ⟨r,t,u,v,hu,labR,labS,phase,fw,bw,diagR,diagS,?_⟩
    intro c q j w hd same read
    have matchPoint := allPoints c q j hd
    obtain ⟨hidx,hx,hq,patch,_,_,_,atq,_,scales⟩ := matchPoint
    have same' : P1P1Same l m z (Q.modPatch (root.atlas.index c)).1
        (Q.modPatch (root.atlas.index c)).2 (q 0,q 1) := by
      rw [hidx,patch]
      exact same
    have src := sources c q hx hq same'
    rw [hidx] at src
    have one := (scales 1 one_ne_zero).2.1
    have key := src.2.2.2 (cover.valid c j).edge p atq.inner one
    refine ⟨allPoints c q j hd,src.1,key,rfl,?_,?_⟩
    · rw [qtau]
    · unfold h912RechartActV1
      rw [qact]
  obtain ⟨_,factor,rho,zero,rest⟩ := (realize Can β shared).1 _ Q root hQ
  refine ⟨atlas,?_,allPoints,liftLeg,factor,rho,liftLeg d.rhoLeg rho.1,
    liftLeg d.betaLeg (rest zero).2.1.1,zero,rest⟩
  intro l m z
  obtain ⟨i,c,q,j,hidx,hl,hc,hd,hw,patch,same,_⟩ := sky.2 l m z
  exact ⟨i,c,q,j,hidx,hl,hc,hd,hw,patch,same,allPoints c q j hd⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
