module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_canonical_family_tractor_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_normalized_spinor_scale
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_buffered_hit_rescale

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_4_3_canonical_family_tractor_data_v1 (hn : T_4_3_normalized_spinor_scale)
    (hr : T_4_3_buffered_hit_rescale) : T_4_3_canonical_family_tractor_data := by
  intro Λ g ι U O φ α c Q G H I Y T hcan
  obtain ⟨lab,F,γ,P,ρ,r,r₁,K,Tm,h₁,h5,h3,hrρ,hK,hg,hF,hflow,htransport,hbound,hstay,hU,hO,hφ,hHil,hForm,hSections,hQ⟩ := hcan
  refine ⟨lab,F,γ,P,ρ,r,r₁,K,Tm,h₁,h5,h3,hrρ,hK,hF,hflow,hg,hbound,hU,hHil,hstay,hQ,
    ?_,⟨htransport,hφ,hForm,hSections⟩,?_⟩
  · intro i j w w' hw hw'
    constructor
    · intro hs
      obtain ⟨_,τ,hj,_,_⟩ := hφ i j w hs.1
      have hcoord : φ i j w = w' := hs.2
      exact ⟨_,τ,by simpa only [← hcoord] using hj⟩
    · rintro ⟨b,τ,hh⟩
      have hm : w ∈ O i j := by
        rw [hO]
        exact ⟨hw,w',hw',b,τ,hh⟩
      obtain ⟨_,_,_,hu,_⟩ := hφ i j w hm
      exact ⟨hm,(hu w' b τ hw' hh).1.symm⟩
  intro i w hw hx
  let c₀ := lab i
  let z := hitDir w
  let x := hitBase c₀ w
  let y := Q x c₀.1 c₀.2 z
  let a := p1Normal c₀.1 z.1
  let b := p1Normal c₀.2 z.2
  let k := (F x).mulVec (nullDir (a.1,b.1) (a.2,b.2))
  have hc : w ∈ canonChart r c₀ := hU i ▸ hw
  obtain ⟨ha,hb,u,hu,hline⟩ := hn c₀ z
  have hd : canonDir F c₀ w = u • k := by
    change (F x).mulVec (nullDir c₀ z) = u • k
    rw [hline,Matrix.mulVec_smul]
  have hk : ‖k‖ < K := hbound _ x _ hc.1 (lt_of_le_of_lt ha (by norm_num)) (lt_of_le_of_lt hb (by norm_num))
  have hck : ‖u • k‖ < K := hd ▸ hbound c₀ x z hc.1 hc.2.1 hc.2.2
  obtain ⟨hy,scale,τ,_,hhit⟩ := hQ x hx c₀.1 c₀.2 z
  have he := hr g F γ ρ r K Tm (fun y hy => ⟨(hg y hy).1,(hg y hy).2.2⟩) hflow hstay
    x k (lab y.1) y.2 scale τ u hc.1 hk hck hu hhit
  rw [← hd] at he
  have hm : w ∈ O i y.1 := by
    rw [hO]
    exact ⟨hw,y.2,hy,_,_,he⟩
  obtain ⟨_,t,_,huniq,_⟩ := hφ i y.1 w hm
  exact ⟨hm,(huniq y.2 _ _ hy he).1.symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
