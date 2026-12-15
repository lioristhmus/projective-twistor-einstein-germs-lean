module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_reindex_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

-- Retain both original contact maps on every pulled-back contact ball.
-- Only the parameter windows change. The coordinate symbols retain their
-- compact factorial bounds by the family transport result.
private lemma pullGerm (coord : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {σ : E → E} (oU : IsOpen U) (an : AnalyticOnNhd ℂ σ U)
    {p : E} (hp : p ∈ U) {q q' : F1PhasePt} {K : E → F1ZSym → F1ZSym}
    (h : H3LocalOperatorGermV5 (σ p) q q' K) :
    H3LocalOperatorGermV5 p q q' (K ∘ σ) := by
  obtain ⟨Δ,S,T,Φ,Ψ,c,oΔ,mΔ,oS,cS,sS,oT,cT,sT,mT,eq,maps,sheaf,co,ct⟩ := h
  let A := U ∩ σ ⁻¹' Δ
  have oa : IsOpen A := an.continuousOn.isOpen_inter_preimage oU oΔ
  have aa : AnalyticOnNhd ℂ σ A := an.mono inter_subset_left
  have ma : MapsTo σ A Δ := fun _ hx => hx.2
  refine ⟨A,S,T,Φ ∘ σ,Ψ ∘ σ,c ∘ σ,oa,⟨hp,mΔ⟩,oS,cS,sS,oT,cT,sT,mT,eq,
    fun u hu => maps _ (ma hu),fun u hu => sheaf _ (ma hu),
    fun l => coord.1 σ A Δ T 0 (fun u => K u (f1ZCoordY l)) oa aa ma (co l),?_⟩
  intro u hu z hz
  obtain ⟨G,r,oG,mg,_,hr,hΦ,hΨ,hc,hn,hform,hl,hr'⟩ := ct (σ u) (ma hu) z hz
  let g := fun x : E × P9Pt => (σ x.1,x.2)
  have ag (x : E × P9Pt) (hx : x.1 ∈ A) : AnalyticAt ℂ g x :=
    ((aa _ hx).comp analyticAt_fst).prod analyticAt_snd
  exact ⟨A ∩ σ ⁻¹' G,r,aa.continuousOn.isOpen_inter_preimage oa oG,⟨hu,mg⟩,
    inter_subset_left,hr,
    fun x hx => (hΦ (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (ag x hx.1.1),
    fun x hx => (hΨ (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (ag x hx.1.1),
    fun x hx => (hc (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (ag x hx.1.1), hn,
    fun v hv => hform _ hv.2,
    (ag (u,f1PhaseToContact z) hu).continuousAt.tendsto.eventually hl,
    (ag (u,Φ (σ u) (f1PhaseToContact z)) hu).continuousAt.tendsto.eventually hr'⟩

private lemma pullPair (coord : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U W : Set E} {σ : E → E} (oU : IsOpen U) (an : AnalyticOnNhd ℂ σ U)
    {X Y : Set F1PhasePt} {f r : E → F1PhasePt → F1PhasePt}
    {k j : E → F1ZSym → F1ZSym} (h : H3ConicPairV5 W X Y f r k j) :
    H3ConicPairV5 (U ∩ σ ⁻¹' W) X Y (f ∘ σ) (r ∘ σ) (k ∘ σ) (j ∘ σ) := by
  let g := fun x : E × F1PhasePt => (σ x.1,x.2)
  have ag (x : E × F1PhasePt) (hx : x.1 ∈ U) : AnalyticAt ℂ g x :=
    ((an _ hx).comp analyticAt_fst).prod analyticAt_snd
  refine ⟨an.continuousOn.isOpen_inter_preimage oU h.base,h.first,h.second,h.cone,h.cone',
    fun x hx => (h.analytic (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (ag x hx.1.1),
    fun x hx => (h.analytic' (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (ag x hx.1.1),
    fun p hp => h.scales _ hp.2,fun p hp => h.scales' _ hp.2,?_,?_,
    fun p hp => h.localize _ hp.2,fun p hp => h.localize' _ hp.2,
    fun p hp => h.cancel _ hp.2⟩
  · intro p hp z hz m
    obtain ⟨eq,germ,form⟩ := h.regular (σ p) hp.2 z hz m
    exact ⟨eq,pullGerm coord oU an hp.1 germ,form⟩
  intro p hp z hz m
  obtain ⟨eq,germ,form⟩ := h.regular' (σ p) hp.2 z hz m
  exact ⟨eq,pullGerm coord oU an hp.1 germ,form⟩

-- The incidence on the new axis is the original one at the image point.
-- Apply the joint action theorem on the new parent to allow sections
-- that do not descend through the parameter map.
theorem S_h_4_joint_reindex_v6_v1
    (coord : T_9_12_coordinate_to_family_transport_v1)
    (actions : T_h_3_origin_action_v6) : T_h_4_joint_reindex_v6 := by
  intro D ι _ _ _ O i b U F σ R hb oU hF
  have an : AnalyticOnNhd ℂ σ U := fun x hx => analyticAt_fst.prod (hF x hx)
  let a : H3JointVertexV5 (D × MPt) :=
    ⟨U ∩ σ ⁻¹' b.W, b.V, b.z, b.θ, b.old, b.f ∘ σ, b.r ∘ σ, b.up ∘ σ, b.down ∘ σ⟩
  have ha : H3VertexRealizesV5 R i a :=
    ⟨hb.angles,hb.pos,hb.slope,pullPair coord oU an hb.pair,
      fun μ hμ => hb.subset (σ μ) hμ.2,fun μ hμ => hb.maps (σ μ) hμ.2,
      fun μ hμ => hb.axis (σ μ) hμ.2⟩
  have laws := (actions R i a ha).1
  refine ⟨a,rfl,ha,laws,rfl,?_⟩
  intro V z t X B T ov pz pt sub ox cx sx ob sb maps m d P v hP hv
  obtain ⟨up,act,jet⟩ := (laws V z t X ov pz pt sub ox cx sx).2 B ob sb maps m d P v hP hv
  refine ⟨up,act,?_⟩
  intro l n x hx
  have analytic := (jet l n x hx).1
  exact ⟨analytic,analytic,fun _ _ => rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
