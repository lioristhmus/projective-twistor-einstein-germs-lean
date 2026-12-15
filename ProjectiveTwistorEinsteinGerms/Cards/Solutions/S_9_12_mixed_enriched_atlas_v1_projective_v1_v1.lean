module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_enriched_atlas_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_atlas_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_join_v1_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

-- Keep the same local construction for the pointwise and finite conclusions.
private lemma mixedKeepLocal {P Q : Prop} (cover : P → Q) (p : P) : P ∧ Q :=
  ⟨p,cover p⟩

/-- Insert the joint normal form before choosing the finite cover. The
pointed box in the last module comparison supplies its actual width.
Only the first component of each tagged conclusion is needed, since it
already includes the original patch with the same witnesses. -/
theorem S_9_12_mixed_enriched_atlas_v1_projective_v1_v1
    (atlas : T_9_12_mixed_atlas_v1_projective_v1) (joinPatch : T_9_12_mixed_join_v1_projective_v1) :
    T_9_12_mixed_enriched_atlas_v1_projective_v1 := by
  intro k ι V₁ E₁ U₁ C₁ α β _ _ _ _ _ _ _ a Tin Rrad D₁ L₁ O sites F
    Ω R T G A E₀ φ γ center δ r H τH hsep hits hφ frame
    m P a_gen W B ℓ ℓMax K' Cc Tb Tin' e
    ha hP hw hW hB Param K Q J₀ p D S Y E ψ agrees ready₀ domain hdom hK hready
    I Ki hKi hsub Base Reading Sky hit read core old u model joined Good
  have h := atlas F hsep hits hφ frame e ha hP hw hW hB domain hdom hK hready I Ki hKi hsub
  have both := mixedKeepLocal (h.2.2.2.2.2.2 Good) (by
    rintro a₁ ⟨⟨s₀,z₀⟩,r₀⟩ hcore width hwidth patch
    obtain ⟨hroot,hX,hV,hchart,hread,Δ₀,V₀,angle,hA,ρ,g,hf,Δ,a₀,b₀,L,Tgt,V,W',
      kQ,kInv,hE,η,ε,t,hclock,Δᵣ,Dᵣ,hrev⟩ := patch
    obtain ⟨B₀,U₀,chart,hmodule⟩ := hrev.2.2.2.2.2.2.2.2.2
    -- Read the equality on the original pointed box, preserving the
    -- entire moving module action for the conclusion.
    obtain ⟨_,_,_,_,_,_,hbox⟩ := hmodule.2.2.2.2.2.2.2
    have hleg := hbox.2.2.2.2.2.2.2
    let j := J₀.index a₁
    let f := fun s z => atlasCoord (D s).phi
      (H s (P.physicalChart I) (storedMoser (Y s) I false z)) j
    let c := fun s z => p81ContactForm (f s z) (fderiv ℂ (f s) z (Pi.single 0 1))
    have hV₀ := hA.2.2.2
    have hangle := hV₀.2.2.2
    have hframe := hangle.2.2.2.2.2.2.2
    have hcontact := hf.2.2.2.2.2.2.1
    have hquant := hE.2.2.2.2.2.2.2.2.2.2.2
    have hphase := hquant.2.2.2.2
    have cmp := joinPatch F s₀ z₀ a₁ r₀ chart Δ₀ V₀ angle f g c ρ width Δ a₀ L Tgt V W' kQ kInv
      hcore.1.2 hroot hA.1 hA.2.1 hV₀.1 hV₀.2.1 hangle.1 hangle.2.1
      hangle.2.2.2.1 hangle.2.2.2.2.1
      (fun p hp => by
        have hv := (hframe p hp).2.2.2.2.2.2.2.2.2
        exact ⟨hv.1,hv.2.1⟩)
      hf.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
      (fun s hs z hz => (hcontact s hs z hz).2)
      hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
      hquant.1 hquant.2.2.1 hquant.2.2.2.1
      (fun x hx => ⟨(hphase.1 x hx).1,(hphase.1 x hx).2.1⟩)
      (fun s hs z hz t ht => by
        have hx := (hphase.2.1 s hs z hz).2 t ht
        exact ⟨hx.1,hx.2.1⟩)
      hwidth (fun s hs z hz hsky => (hleg s hs z hz hsky).2.2.2.1)
    obtain ⟨Bi,ρi,ai,bi,Ni,Li,Wi,ki,kiInv,Bj,Lj,Wj,Ωχ,Yt,Ys,R',Ω₀,Xt,Xs,
      liou,gen,orig,ang,height,Ω₁,ρt,ρs,zt,ht,zs,hs,X,Y₁,M,N,tubes,
      Ω',St,Rs,Ss,z,t',Bmod,Cmod,box,jets⟩ := cmp
    obtain ⟨v,hv,hle,hdoms⟩ := box
    refine ⟨v,hv,hle,width,hle,hwidth,hroot,hX,hV,hchart,hread,Δ₀,V₀,angle,hA,ρ,g,hf,
      Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hE,η,ε,t,hclock,Δᵣ,Dᵣ,hrev.1,hrev.2.1,
      hrev.2.2.1,hrev.2.2.2.1,hrev.2.2.2.2.1,hrev.2.2.2.2.2.1,
      hrev.2.2.2.2.2.2.1,hrev.2.2.2.2.2.2.2.1,hrev.2.2.2.2.2.2.2.2.1,
      B₀,U₀,chart,?_,hmodule⟩
    exact ⟨Bi,ρi,ai,bi,Ni,Li,Wi,ki,kiInv,Bj,Lj,Wj,Ωχ,Yt,Ys,R',Ω₀,Xt,Xs,
      liou,gen,orig,ang,height,Ω₁,ρt,ρs,zt,ht,zs,hs,X,Y₁,M,N,tubes,
      Ω',St,Rs,Ss,z,t',Bmod,Cmod,⟨hv,hle,hdoms⟩,jets⟩)
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,?_⟩
  · intro c y hy
    obtain ⟨w,hpos,hp⟩ := h.1 c y hy
    obtain ⟨v,hv,_,good⟩ := both.1 c y hy w hpos hp
    exact ⟨v,hv,good⟩
  obtain ⟨n,z,radius,width,margin,hpos,htag,hcover⟩ := both.2
  refine ⟨n,z,radius,width,margin,hpos,?_,hcover⟩
  intro t
  have ht := htag t
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1.1,ht.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
