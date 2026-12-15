module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_named_native_link_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

theorem S_h_4_named_native_link_v6_v1
 :
    T_h_4_named_native_link_v6 := by
  intro D ι κ _ _ O Z f h i j a b p₀ v u ct cs named
  constructor
  · intro sys L M hL hM
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,χ,χInv,J,Φ,Ψ,c,
      b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,Δ,S₀,U₀,B,A,k,back,
      c1,c2,c3,c4,c5,c6,c7,c8,c9,hwork⟩ := sys
    change χ (p₀,0) v = u at b1
    rw [← b1] at hM
    obtain ⟨Ω,St,R,Ss,z,t,r,F,G,
      d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,endData⟩ := hwork L M hL hM
    let l : H4NativeLinkV6 D ι κ :=
      ⟨i,j,a,b,v,u,ct,cs,χ,χInv,J,Φ,Ψ,c,Δ,S₀,U₀,B,A,k,back,Ω,St,R,Ss,z,t,r,F,G⟩
    refine ⟨l,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,d10,d11⟩
    exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,
      c1,c2,c3,c4,c5,c6,c7,c8,c9,d1,d2,d3,d4,d5,d6,d7,d8,d9,endData⟩
  · intro box sys
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,χ,χInv,J,Φ,Ψ,c,
      b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,Δ,S₀,U₀,B,A,k,back,
      c1,c2,c3,c4,c5,c6,c7,c8,c9,hwork⟩ := sys
    obtain ⟨smaller,Ω₀,St₀,ebox,R₀,Ss₀,z₀,t₀,r₀,F₀,G₀,
      h1,h2,h3,h4,h5,h6,h7,h8,h9,_,_,rest⟩ := hwork
    let l₀ : H4NativeLinkV6 D ι κ :=
      ⟨i,j,a,b,v,u,ct,cs,χ,χInv,J,Φ,Ψ,c,Δ,S₀,U₀,B,A,k,back,Ω₀,St₀,R₀,Ss₀,z₀,t₀,r₀,F₀,G₀⟩
    refine ⟨l₀,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,ebox,?_⟩
    · exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,
        c1,c2,c3,c4,c5,c6,c7,c8,c9,h1,h2,h3,h4,h5,h6,h7,h8,h9,rest⟩
    intro L M hL hM
    change χ (p₀,0) v = u at b1
    rw [← b1] at hM
    obtain ⟨Ω,St,R,Ss,z,t,r,F,G,
      d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,endData⟩ := smaller L M hL hM
    let l : H4NativeLinkV6 D ι κ :=
      ⟨i,j,a,b,v,u,ct,cs,χ,χInv,J,Φ,Ψ,c,Δ,S₀,U₀,B,A,k,back,Ω,St,R,Ss,z,t,r,F,G⟩
    refine ⟨l,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,d10,d11,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,
      c1,c2,c3,c4,c5,c6,c7,c8,c9,d1,d2,d3,d4,d5,d6,d7,d8,d9,endData⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
