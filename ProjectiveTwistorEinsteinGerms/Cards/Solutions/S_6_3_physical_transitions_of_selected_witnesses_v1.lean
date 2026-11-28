module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transitions_of_selected_witnesses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_models_in_physical_buffer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_physical_transition_mark
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transition_jets_from_material
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- Physical transitions of the actual finite lift and the original Cartan
ray atlas. At the two compact model points the chart centers are identified
in physical coordinates. The overlaps are open jointly in amplitude and
source position. -/
private theorem physicalTransitionsOfSelectedWitnesses (compactModelsInPhysicalBuffer : T_6_3_compact_models_in_physical_buffer) (compactPhysicalTransitionMark : T_4_2_sky_branch → T_4_2_sky_glue → T_6_3_compact_physical_transition_mark) (physicalTransitionJetsFromMaterial : T_4_2_sky_branch → T_4_2_sky_glue → T_6_3_physical_transition_jets_from_material)
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    {N k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {D : GenerationDomains} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    {W : CartanGenerationWitness k}
    (p : GenerationParam k) (hp : p ∈ a.base) (present : IsGenerationPresentation P)
    (finite : IsLaunchFiniteMetricTransport N P (a.label p) D L A)
    (cartan : IsCartanGenerationWitness P a W) (material : MaterialPositionComparison N P A W p)
    (i j : K5Chart) (z : P9Pt) (marked : CompactModelSkyOverlap i j z) :
    let R := generationPhysicalRay P (a.label p) L A
    let S := W.ray p
    let w := generationFlatToPhysical z
    let v := generationFlatToPhysical (k5Transition i j z)
    let φ := fun u : ℂ × P9Pt => (R u.1).2.2.1 i j u.2
    let ψ := fun u : ℂ × P9Pt => (S u.1).2.2.1 i j u.2
    φ (0,w) = v ∧ ψ (0,w) = v ∧ AnalyticAt ℂ φ (0,w) ∧ AnalyticAt ℂ ψ (0,w) ∧
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,w), u.2 ∈ (R u.1).2.1 i j ∧ u.2 ∈ (S u.1).2.1 i j) ∧
    ∀ᶠ x in 𝓝 w, jetTruncVec N (fun e => φ (e,x)) = jetTruncVec N (fun e => ψ (e,x)) := by
  intro R S w v φ ψ
  let transF := fun e => (R e).2.2.1
  let transC := fun e => (S e).2.2.1
  have f : ∀ᶠ e in 𝓝 (0:ℂ), IsHitFlowData (L.metric e) (A.frame e) (A.geodesic e)
      A.ambientRadius A.chartRadius A.velocityBound A.timeRadius ∧
      IsHitTransition (A.frame e) (A.geodesic e) A.timeRadius A.chartRadius P.physicalChart (transF e) :=
    finite.1.mono fun _ data => ⟨data.1,data.2.2⟩
  have near : ∀ᶠ e in 𝓝 (0:ℂ), e ∈ closedBall (0:ℂ) W.Tb :=
    closedBall_mem_nhds 0 (zero_lt_one.trans cartan.1)
  have read := near.mono fun e h => (cartan.2.2.2.2.2 p hp e h).2.2.2.2.2.2.1
  have g : ∀ᶠ e in 𝓝 (0:ℂ), IsHitFlowData (W.metric p e) (W.frame p e) (W.geodesic p e)
      W.radius W.chartRadius W.velocityBound W.timeRadius ∧
      IsHitTransition (W.frame p e) (W.geodesic p e) W.timeRadius W.chartRadius P.physicalChart (transC e) := by
    filter_upwards [near,read] with e h hr
    have data := cartan.2.2.2.2.2 p hp e h
    refine ⟨data.2.2.2.1,?_⟩
    change IsHitTransition _ _ _ _ _ ((W.ray p e).2.2.1)
    rw [hr]
    exact data.2.2.2.2.2.1
  obtain ⟨α,r,hα,hr,mat⟩ := material
  have buf := compactModelsInPhysicalBuffer P present i j z marked hr
  have inDom : (0:ℂ) ∈ ball 0 α ∧ ‖hitBase (P.physicalChart i) w‖ < r/5 ∧
      ‖(rechartHitDirection (P.physicalChart i) (P.physicalChart j) w).1‖ < 5/4 ∧
      ‖(rechartHitDirection (P.physicalChart i) (P.physicalChart j) w).2‖ < 5/4 :=
    ⟨mem_ball_self hα,buf.1,buf.2.2.2.2.2⟩
  have m := mat j
  have x := physicalTransitionJetsFromMaterial branch glue N P present L.metric (W.metric p)
    A.frame (W.frame p) A.geodesic (W.geodesic p) A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
    W.radius W.chartRadius W.velocityBound W.timeRadius transF transC i j z marked f g
    r hr (m.1 _ inDom) (m.2.1 _ inDom) m.2.2
  refine ⟨compactPhysicalTransitionMark branch glue P present (transF 0) f.self_of_nhds.1
    f.self_of_nhds.2 i j z marked,compactPhysicalTransitionMark branch glue P present (transC 0)
    g.self_of_nhds.1 g.self_of_nhds.2 i j z marked,x.1,x.2.1,?_,x.2.2.2⟩
  filter_upwards [x.2.2.1,continuous_fst.continuousAt.tendsto.eventually read] with u hu hread
  refine ⟨hu.1,?_⟩
  change u.2 ∈ (W.ray p u.1).2.1 i j
  rw [hread]
  exact hu.2

/-- The card `T_6_3_physical_transitions_of_selected_witnesses`. -/
theorem S_6_3_physical_transitions_of_selected_witnesses_v1
    (h1 : T_6_3_compact_models_in_physical_buffer)
    (h2 : T_6_3_compact_physical_transition_mark)
    (h3 : T_6_3_physical_transition_jets_from_material)
    (h4 : T_4_2_sky_branch)
    (h5 : T_4_2_sky_glue) :
    T_6_3_physical_transitions_of_selected_witnesses := by
  unfold T_6_3_physical_transitions_of_selected_witnesses
  intro N k P a D L A W p hp present finite cartan material i j z marked
  exact @physicalTransitionsOfSelectedWitnesses h1 (fun _ _ => h2) (fun _ _ => h3) h4 h5 N k P a D L A W p hp present finite cartan material i j z marked

end ProjectiveTwistorEinsteinGerms.Cards
