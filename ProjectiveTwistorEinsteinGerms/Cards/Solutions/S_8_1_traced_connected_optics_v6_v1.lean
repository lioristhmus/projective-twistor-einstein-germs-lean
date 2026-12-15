module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_traced_connected_optics_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_traced_optical_fan_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 6500000
set_option maxRecDepth 7500

private lemma carry_leg {k : ℕ} {q : GenerationParam k} {b : R4Y}
    {Z : Set R4Y} (hZ : IsPreconnected Z) (hb : b ∈ Z) (J : P81SourceComparison)
    (K : GenerationParam k × R4Y → R4Y) (d u : GenerationParam k × R4Y → ℂ)
    {α β : P81ContactForm} (h : J.IsContactAffine α β)
    (sub : Z ⊆ J.ray.source)
    (edge : ∀ w ∈ Z, AnalyticAt ℂ (fun x => (x.1,K x)) (q,w) ∧
      AnalyticAt ℂ d (q,w) ∧ AnalyticAt ℂ u (q,w))
    (ag : ∀ᶠ w in 𝓝 b, J.ray w = K (q,w) ∧ J.unit w = d (q,w) ∧ J.shift w = u (q,w)) :
    ∀ w ∈ Z, J.ray w = K (q,w) ∧ J.unit w = d (q,w) ∧ J.shift w = u (q,w) := by
  let pad : R4Y → GenerationParam k × R4Y := fun w => (q,w)
  have hp (w) : AnalyticAt ℂ pad w := analyticAt_const.prod analyticAt_id
  have a : AnalyticOnNhd ℂ (K ∘ pad) Z := fun w hw =>
    (analyticAt_snd.comp (edge w hw).1).comp_of_eq (hp w) rfl
  have b' : AnalyticOnNhd ℂ (d ∘ pad) Z := fun w hw =>
    (edge w hw).2.1.comp_of_eq (hp w) rfl
  have c : AnalyticOnNhd ℂ (u ∘ pad) Z := fun w hw =>
    (edge w hw).2.2.comp_of_eq (hp w) rfl
  intro w hw
  exact ⟨(h.1.mono sub).eqOn_of_preconnected_of_eventuallyEq a hZ hb
      (ag.mono fun _ ha => ha.1) hw,
    (h.2.2.1.mono sub).eqOn_of_preconnected_of_eventuallyEq b' hZ hb
      (ag.mono fun _ ha => ha.2.1) hw,
    (h.2.2.2.1.mono sub).eqOn_of_preconnected_of_eventuallyEq c hZ hb
      (ag.mono fun _ ha => ha.2.2) hw⟩

private lemma transition_at (A B : P81SourceComparison) (w : R4Y)
    (ha : w ∈ A.ray.source) (hb : w ∈ B.ray.source) :
    let C := A.inverse.comp B
    let z := A.ray w
    z ∈ C.ray.source ∧ C.ray z = B.ray w ∧
      C.unit z = B.unit w * (A.unit w)⁻¹ ∧
      C.shift z = B.shift w - (B.unit w)⁻¹ * A.unit w * A.shift w := by
  intro C z
  change (z ∈ A.ray.target ∧ A.ray.symm z ∈ B.ray.source) ∧
    B.ray (A.ray.symm z) = _ ∧ B.unit (A.ray.symm z) * (A.unit (A.ray.symm z))⁻¹ = _ ∧
    (B.unit (A.ray.symm z))⁻¹ * (-(A.unit (A.ray.symm z) * A.shift (A.ray.symm z))) +
      B.shift (A.ray.symm z) = _
  rw [show A.ray.symm z = w from A.ray.left_inv ha]
  exact ⟨⟨A.ray.map_source ha,hb⟩,rfl,rfl,by ring⟩

theorem S_8_1_traced_connected_optics_v6_v1
    (fan : T_8_1_traced_optical_fan_v6) : T_8_1_traced_connected_optics_v6 := by
  intro P src evaluated finiteRead reads root lift focused k ι _ Ω L S hS K hK hne hsub
  obtain ⟨a,g,r,C,R,ha,h⟩ := fan P src S hS K hK hne hsub
  have hcl := h.2.2.2.1
  refine ⟨a,g,r,C,R,ha,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  intro req B T
  have ans := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 req
  have sub : B.nearby ⊆ a.base := ans.2.1
  have hT := ans.2.2.1
  have form := ans.2.2.2.1
  have mat := ans.2.2.2.2.1
  refine ⟨ans.1,sub,hT,form,mat,ans.2.2.2.2.2.1,ans.2.2.2.2.2.2.1,?_⟩
  intro A _ κ _ U E ho hu hE same hα hβ idx targets fam
  have both := ans.2.2.2.2.2.2.2 U E ho hu hE same hα hβ
  refine ⟨?_,both.2⟩
  intro X Z hX hXu hZ XZ
  obtain ⟨δ,hd,use⟩ := both.1 X Z hX hXu hZ
  refine ⟨δ,hd,?_⟩
  intro aa bb
  obtain ⟨J,r',hcover,legs⟩ := use aa bb
  refine ⟨J,r',hcover,?_⟩
  intro v mv
  obtain ⟨hv,ρ,i,c,c',j,f,F,K,K',d,u,τ,hr,hs,ha₀,he,hx,hF,hq⟩ := legs v mv
  refine ⟨hv,ρ,i,c,c',j,f,F,K,K',d,u,τ,?_⟩
  intro y l M N D image G H lift' between mult shift
  refine ⟨hr,hs,ha₀,he,hx,hF,?_⟩
  intro q mq
  obtain ⟨ou,di,V,R',W,U',h,Q,cal,core,agr,data⟩ := hq q mq
  refine ⟨ou,di,V,R',W,U',h,Q,cal,core,agr,?_,data⟩
  intro U₀ hu₀ center hD e t se st w hw A' x
  have leg (j₀ : Option A) (sj : U₀ ⊆ (Q j₀).ray.source) :=
    carry_leg (q := q) hu₀ center (Q j₀) (K j₀) (d j₀) (u j₀) (core j₀).2.2.2.1 sj
      (fun z hz => by
        have hz' := (he j₀).2.2.2.1 (q,z) (hD z hz)
        exact ⟨hz'.1,hz'.2.1,hz'.2.2.1⟩)
      (agr.mono fun z hz =>
        ⟨(hz.2 j₀).2.1,(hz.2 j₀).2.2.1,(hz.2 j₀).2.2.2.1⟩)
  obtain ⟨ke,de,ue⟩ := leg e se w hw
  obtain ⟨kt,dt,ut⟩ := leg t st w hw
  have ev := transition_at (Q e) (Q t) w (se hw) (st hw)
  dsimp only at ev
  rw [ke,kt,de,dt,ue,ut] at ev
  refine ⟨ke,de,ue,⟨(q,w),hD _ hw,rfl⟩,?_⟩
  have back : N e x = (q,w) := ((he e).2.2.2.1 (q,w) (hD w hw)).2.2.2.2.1
  dsimp only [between,Function.comp_apply,mult,shift]
  rw [back]
  refine ⟨ev.1,ev.2.1,ev.2.2.1,ev.2.2.2,?_⟩
  intro z
  change (A'.ray (K e (q,w)),(A'.unit (K e (q,w)))⁻¹ * z + A'.shift (K e (q,w))) = _
  rw [ev.2.1,ev.2.2.1,ev.2.2.2]

end ProjectiveTwistorEinsteinGerms.Cards

end
