module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_overlap_germ_of_marked_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_buffered_target_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_inverse_data
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Metric Set

open scoped Topology

private theorem overlap_saturation_of_atlas_closed_graph (S : RayTuple K5Chart)
    (atlas : IsHoloAtlas 5 S.1 S.2.1 S.2.2.1) (i j : K5Chart)
    {V : Set P9Pt} (opened : IsOpen V) (connected : IsPreconnected V)
    (source : V ⊆ S.1 i) (Ψ : P9Pt → P9Pt) (target : MapsTo Ψ V (S.1 j))
    (regular : ContinuousOn Ψ V) (eqn : EqOn (S.2.2.1 i j) Ψ (V ∩ S.2.1 i j))
    {z : P9Pt} (inside : z ∈ V) (seed : z ∈ S.2.1 i j) :
    V ⊆ S.2.1 i j := by
  let A : Set V := Subtype.val ⁻¹' S.2.1 i j
  have openA : IsOpen A := (atlas.2.1 i j).1.preimage continuous_subtype_val
  have closedA : IsClosed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro s x hs hx
    have sx : Tendsto (fun n => (s n).1) atTop (𝓝 x.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hx
    have sv : ∀ n, (s n).1 ∈ S.2.1 i j := hs
    have ty : Tendsto (fun n => S.2.2.1 i j (s n).1) atTop (𝓝 (Ψ x.1)) := by
      rw [show (fun n => S.2.2.1 i j (s n).1) = (fun n => Ψ (s n).1) from
        funext (fun n => eqn ⟨(s n).2,sv n⟩)]
      exact ((regular x.1 x.2).continuousAt (opened.mem_nhds x.2)).tendsto.comp sx
    exact (atlas.2.2.2.2.2.2.2 i j x.1 (source x.2) (Ψ x.1) (target x.2)
      ⟨fun n => (s n).1,sv,sx,ty⟩).1
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp connected
  have all : A = Set.univ := (show IsClopen A from ⟨closedA,openA⟩).eq_univ ⟨⟨z,inside⟩,seed⟩
  intro v hv
  change (⟨v,hv⟩ : V) ∈ A
  rw [all]
  exact Set.mem_univ _

private theorem geometry_atlas {D : GenerationDomains} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart}
    (h : IsStoredRayGeometry D Y S) : S.1 = D.chart ∧ IsHoloAtlas 5 S.1 S.2.1 S.2.2.1 := by
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact ⟨h.1,h.2.2.2.2.2.2.2.1⟩

private theorem transition_eq_actualConjugate
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {physical S : RayTuple K5Chart} (law : IsLaunchChartNormalization P D Y physical S)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ S.2.1 i j) :
    S.2.2.1 i j z = storedMoser Y j true (physical.2.2.1 i j (storedMoser Y i false z)) := by
  rcases physical with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact (law.2.1 i j z hz).2.2.1

/-- An actual physical hit and one marked seed at each small amplitude
fill a common amplitude and spatial neighborhood in the stored overlap.
The atlas closed-graph condition is applied with both limits in the charts. -/
private theorem storedOverlapGerm_of_markedSeed (actualMoserBufferedTargetGerm : T_6_3_actual_moser_buffered_target_germ) (actualMoserInverseData : T_6_3_actual_moser_inverse_data) {k : ℕ} (base : Set (GenerationParam k))
    (p : GenerationParam k) (hp : p ∈ base) (r : ℝ) (hr : 0 ≤ r)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (physical S : ℂ → RayTuple K5Chart) (dom : HasCommonSkyBuffer D)
    (reg : ∀ s, StoredRayAnalyticOn base r D Y s)
    (center : IsActualCentralStorage D (Y p 0) (S 0))
    (laws : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (physical ε)) D (Y p ε) ∧
      IsLaunchChartNormalization P D (Y p ε) (physical ε) (S ε) ∧
      IsStoredRayGeometry D (Y p ε) (S ε))
    (i j : K5Chart) (z : P9Pt) (hz : CompactModelSkyOverlap i j z)
    (seed : ∀ᶠ ε in 𝓝 (0 : ℂ), z ∈ (S ε).2.1 i j) :
    let target := fun u : ℂ × P9Pt => (physical u.1).2.2.1 i j (storedMoser (Y p u.1) i false u.2)
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), storedMoser (Y p u.1) i false u.2 ∈ (physical u.1).2.1 i j) →
    target (0,z) = generationFlatToPhysical (k5Transition i j z) → AnalyticAt ℂ target (0,z) →
    ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
      u.2 ∈ (S u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap D (Y p u.1) (physical u.1) i j := by
  intro target hit value analytic
  let z' := k5Transition i j z
  let source := fun u : ℂ × P9Pt => (u.1,target u)
  let J := moserAtAmplitude (Y p) j true
  let Ψ := fun u : ℂ × P9Pt => J (source u)
  have path := laws.mono fun _ h => h.1
  have geom := laws.self_of_nhds.2.2
  obtain ⟨_,_,aJ,_⟩ := actualMoserInverseData base p hp r hr P D Y physical S dom reg
    center geom path j z' hz.2.2
  have atSource : AnalyticAt ℂ source (0,z) := analyticAt_fst.prod analytic
  have sourceValue : source (0,z) = (0,generationFlatToPhysical z') := Prod.ext rfl value
  have aΨ : AnalyticAt ℂ Ψ (0,z) := by
    apply (show AnalyticAt ℂ J (source (0,z)) by rw [sourceValue]; exact aJ).comp (f := source) atSource
  have landed := actualMoserBufferedTargetGerm base p hp r hr P D Y physical S dom reg
    center geom path j z' hz.2.2
  have land : ∀ᶠ u in 𝓝 ((0 : ℂ),z),
      (∀ q : Fin 5, target u ∈ D.core (.moser j true q)) ∧ Ψ u ∈ D.chart j ∧
      storedMoser (Y p u.1) j false (Ψ u) = target u := by
    have limits := atSource.continuousAt.tendsto
    rw [sourceValue] at limits
    exact limits.eventually landed
  obtain ⟨δ,hδ,tube⟩ := dom.2.2.2.2.1
  obtain ⟨⟨h0,h1,h3⟩,h2,h4⟩ := hz.1
  have start : z ∈ D.chart i := tube i ⟨by simpa only [h0,norm_zero] using hδ,
    by simpa only [h1,norm_zero] using hδ,by simpa only [h3,norm_zero] using hδ,
    h2.trans_lt dom.2.1,h4.trans_lt dom.2.1⟩
  have near : ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
      (u.2 ∈ D.chart i ∧ Ψ u ∈ D.chart j ∧ ContinuousAt Ψ u) ∧
      u.2 ∈ bufferedConjugatedOverlap D (Y p u.1) (physical u.1) i j ∧
      (IsLaunchChartNormalization P D (Y p u.1) (physical u.1) (S u.1) ∧
        IsStoredRayGeometry D (Y p u.1) (S u.1)) ∧ z ∈ (S u.1).2.1 i j := by
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually ((dom.2.2.2.1 i).mem_nhds start),
      land,aΨ.eventually_analyticAt,hit,continuous_fst.continuousAt.tendsto.eventually laws,
      continuous_fst.continuousAt.tendsto.eventually seed] with u ui hl ha uh h hSeed
    exact ⟨⟨ui,hl.2.1,ha.continuousAt⟩,⟨ui,uh,hl.1,⟨Ψ u,hl.2.1,hl.2.2⟩⟩,h.2,hSeed⟩
  obtain ⟨b,hb,good⟩ := Metric.eventually_nhds_iff.mp near
  let V := ball z b
  have chart (ε : ℂ) (hε : ε ∈ ball 0 b) (w : P9Pt) (hw : w ∈ V) :=
    good (y := (ε,w)) (by rw [Prod.dist_eq]; exact max_lt hε hw)
  filter_upwards [Metric.ball_mem_nhds ((0 : ℂ),z) hb] with u hu
  have huPair : u.1 ∈ ball (0 : ℂ) b ∧ u.2 ∈ V := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hu
    exact hu
  have central := chart u.1 huPair.1 z (mem_ball_self hb)
  have ⟨Ueq,atlas⟩ := geometry_atlas central.2.2.1.2
  have all : V ⊆ (S u.1).2.1 i j := overlap_saturation_of_atlas_closed_graph
    (S u.1) atlas i j isOpen_ball (convex_ball z b).isPreconnected
    (fun w hw => Ueq.symm ▸ (chart u.1 huPair.1 w hw).1.1)
    (fun w => Ψ (u.1,w)) (fun w hw => Ueq.symm ▸ (chart u.1 huPair.1 w hw).1.2.1)
    (fun w hw => (((chart u.1 huPair.1 w hw).1.2.2).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
    (fun w hw => transition_eq_actualConjugate central.2.2.1.1 i j w hw.2)
    (mem_ball_self hb) central.2.2.2
  exact ⟨all huPair.2,(chart u.1 huPair.1 u.2 huPair.2).2.1⟩

/-- The card `T_6_3_stored_overlap_germ_of_marked_seed`. -/
theorem S_6_3_stored_overlap_germ_of_marked_seed_v1
    (h1 : T_6_3_actual_moser_buffered_target_germ)
    (h2 : T_6_3_actual_moser_inverse_data) :
    T_6_3_stored_overlap_germ_of_marked_seed := by
  unfold T_6_3_stored_overlap_germ_of_marked_seed
  intro k base p hp r hr P D Y physical S dom reg center laws i j z hz seed
  exact @storedOverlapGerm_of_markedSeed h1 h2 k base p hp r hr P D Y physical S dom reg center laws i j z hz seed

end ProjectiveTwistorEinsteinGerms.Cards
