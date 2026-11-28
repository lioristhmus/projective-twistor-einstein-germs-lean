module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_maximal_projected_leaf
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_whole_integral_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_short_single_arc
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_projective_arc

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology WithLp


theorem S_4_2_family_maximal_projected_leaf_v1 (whole : T_4_2_family_whole_integral_chart)
    (single : T_4_2_family_short_single_arc) (project : T_4_2_short_projective_arc) :
    T_4_2_family_maximal_projected_leaf := by
  classical
  intro ρ R K T hR hRT hρ
  obtain ⟨rw₀,pw,hw⟩ := whole ρ R K T hR hRT hρ
  obtain ⟨ri,pi,allr⟩ := single ρ R K T hR hRT hρ
  refine ⟨min rw₀ ri,lt_min pw pi,?_⟩
  intro g F γ hf r hr hs P
  have hi : ∀ (Y : Type) [TopologicalSpace Y] [PreconnectedSpace Y] (P : Y → ShortDirection g r),
      (∀ a : Y, ∃ (V : Set ℂ) (c k : ℂ → Point) (s : ℂ), IsOpen V ∧ IsPreconnected V ∧ s ∈ V ∧
        (∀ u ∈ V, AnalyticAt ℂ c u ∧ AnalyticAt ℂ k u ∧ ‖(toLp 2 (c u) : EuclideanSpace ℂ Index)‖ < r ∧
          k u ≠ 0 ∧ metricPair (g (c u)) (k u) (k u) = 0 ∧ deriv c u ≠ 0 ∧
          (∃ b : ℂ, deriv c u = b • k u) ∧
          ∃ b : ℂ, deriv k u + christoffelAction g (c u) (deriv c u) (k u) = b • k u) ∧
        shortRep (P a) (c s) (k s) ∧ ∀ᶠ b in 𝓝 a, ∃ t ∈ V, shortRep (P b) (c t) (k t)) →
      ∀ a b, shortFlowRelated g γ r R K T (P a) (P b) := by
    intro Y _ _ P charts a b
    let π := Quotient.mk (Relation.EqvGen.setoid (shortFlowStep g γ r R K T))
    have loc (y : Y) : ∀ᶠ z in 𝓝 y, π (P y) = π (P z) := by
      obtain ⟨V,c,k,s,ho,hc,hsV,field,rep,near⟩ := charts y
      filter_upwards [near] with z hz
      obtain ⟨t,ht,last⟩ := hz
      apply Quotient.sound
      apply (allr g F γ hf r hr (le_min_iff.mp hs).2 (P y) (P z)).2.mpr
      exact (project g r (P y) (P z)).mpr ⟨V,c,k,s,t,ho,hc,hsV,ht,field,rep,last⟩
    let U := {z : Y | π (P a) = π (P z)}
    have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy => by
      filter_upwards [loc y] with z hz
      exact hy.trans hz
    have oc : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun y hy => by
      filter_upwards [loc y] with z hz
      exact fun h => hy (h.trans hz.symm)
    apply Quotient.exact (s := Relation.EqvGen.setoid (shortFlowStep g γ r R K T))
    change π (P a) = π (P b)
    by_contra ne
    have cover : (Set.univ : Set Y) ⊆ U ∪ Uᶜ := fun y _ => em (y ∈ U)
    obtain ⟨y,_,yes,no⟩ := isPreconnected_univ U Uᶜ op oc cover ⟨a,Set.mem_univ _,rfl⟩
      ⟨b,Set.mem_univ _,ne⟩
    exact no yes
  let integral := fun S : Set (ShortDirection g r) =>
      IsPreconnected S ∧ ∀ y : S,
        ∃ (V : Set ℂ) (c k : ℂ → Point) (e : V → S), IsOpen V ∧ IsPreconnected V ∧
          Topology.IsOpenEmbedding e ∧ y ∈ Set.range e ∧
          (∀ t : V, shortRep (e t).val (c t) (k t)) ∧
          ∀ u ∈ V, AnalyticAt ℂ c u ∧ AnalyticAt ℂ k u ∧
            ‖(toLp 2 (c u) : EuclideanSpace ℂ Index)‖ < r ∧ k u ≠ 0 ∧
            metricPair (g (c u)) (k u) (k u) = 0 ∧ deriv c u ≠ 0 ∧
            (∃ a : ℂ, deriv c u = a • k u) ∧
            ∃ b : ℂ, deriv k u + christoffelAction g (c u) (deriv c u) (k u) = b • k u
  let X := {Q | shortFlowRelated g γ r R K T P Q}
  change IsGreatest {S | P ∈ S ∧ integral S} X
  obtain ⟨U,p,c,k,op,conv,_,e,rep,data,_⟩ := hw g F γ hf r hr (le_min_iff.mp hs).1 P
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp conv.isPreconnected
  have : PreconnectedSpace X := e.surjective.denseRange.preconnectedSpace e.continuous
  refine ⟨⟨Relation.EqvGen.refl P,isPreconnected_iff_preconnectedSpace.mpr inferInstance,?_⟩,?_⟩
  · intro y
    refine ⟨U,c,k,e,op,conv.isPreconnected,e.isOpenEmbedding,e.surjective y,rep,?_⟩
    intro u hu
    obtain ⟨ch,kh,_,_,ball,cn,kn,z,vec,dk⟩ := data u hu
    exact ⟨ch,kh,ball,kn,z,cn,vec,0,by rw [dk,zero_smul]⟩
  · intro S hS
    obtain ⟨hp,pc,charts⟩ := hS
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp pc
    have inc := hi S Subtype.val (by
      intro y
      obtain ⟨V,c',k',j,vo,vc,emb,⟨t,ht⟩,reps,field⟩ := charts y
      refine ⟨V,c',k',t,vo,vc,t.property,field,ht ▸ reps t,?_⟩
      have near : Set.range j ∈ 𝓝 y := emb.isOpen_range.mem_nhds ⟨t,ht⟩
      filter_upwards [near] with z hz
      obtain ⟨u,rfl⟩ := hz
      exact ⟨u,u.property,reps u⟩)
    intro Q hQ
    exact inc ⟨P,hp⟩ ⟨Q,hQ⟩
end ProjectiveTwistorEinsteinGerms.Cards
