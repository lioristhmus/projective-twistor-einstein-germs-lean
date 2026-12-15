module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_joint_marked_stars_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_initial_at_every_parameter_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_original_closed_stars_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_whole_sky_stars_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

private lemma cs_fact {a b : Bool} {z : ℂ} (h : a ≠ b → z ≠ 0) :
    P1Same a z b (p1FactorCoord a b z) := by
  by_cases e : a = b
  · exact .inl ⟨e,by simp [p1FactorCoord,e]⟩
  exact .inr ⟨e,h e,by simp [p1FactorCoord,e]⟩

theorem S_h_3_prescribed_joint_marked_stars_v6_v1
    (initial : T_h_3_prescribed_initial_at_every_parameter_v6)
    (centres : T_h_3_original_closed_stars_v5)
    (stars : T_h_3_whole_sky_stars_v5) :
    T_h_3_prescribed_joint_marked_stars_v6 := by
  classical
  intro D ι _ _ _ s Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang Old
  have source := (initial s Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal).1
  have same (b) (hb : b ∈ Ω) : O b = O₀ b := by
    dsimp only [O]
    rw [Set.indicator_of_mem hb]
    rfl
  have marked (b) (hb : b ∈ Ω) :
      OpIsLocallyStandardModuleAtV2 (O b) 0 ∧ H3OriginAlgebraV4 (L b) (O b) ∧
      (H3RootDataV4 (O b) → IsH3PointAlgebroidV4 (L b) (O b) ∧
        HasH3PointTransportV4 (O b)) := by
    rw [same b hb]
    exact (source b hb).2
  refine ⟨?_,?_,?_⟩
  · intro μ hμ
    have act := (subP μ hμ).1
    have old := (marked _ act).2.1
    refine ⟨⟨old.1,old.2.1,old.2.2.1,?_,?_⟩,same _ act,?_⟩
    · exact coc μ hμ
    · exact ang μ hμ
    rw [same _ act]
    rfl
  · intro b h
    have hb := (subP _ h).1
    have root : H3RootDataV4 (O b) := by
      let W : Set MPt := {x | (b,x) ∈ P}
      have o : IsOpen W := op.preimage (continuous_const.prodMk continuous_id)
      refine ⟨W,o.mem_nhds h,o,?_,?_,?_,?_,?_⟩
      · exact fun _ _ _ _ _ => Iff.rfl
      · intro i j u v x hx w h₁ h₂
        obtain ⟨analytic,nz⟩ := an (b,x) hx i j (u,v) w h₁ h₂
        refine ⟨?_,nz,rfl,rfl⟩
        let g : MPt × (ℂ × ℂ) → (D × MPt) × (ℂ × ℂ) := fun t => ((b,t.1),t.2)
        have ht : AnalyticAt ℂ g (x,w) :=
          (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
        exact analytic.comp_of_eq ht rfl
      · intro i u v x hx w hw
        have e := units (b,x) hx i (u,v) w hw
        exact ⟨e,show f i i (b,x) (u,v) w ^ 2 = 1 by rw [e,one_pow]⟩
      · intro i j k u v x hx w hi hj hk
        have e := coc (b,x) hx i j k (u,v) w hi hj hk
        exact ⟨e, (mul_pow _ _ 2).symm.trans (congrArg (fun a : ℂ => a^2) e)⟩
      intro i j x σ σ' w hx h₁ h₂ hi hj
      have e := ang (b,x) hx i j σ σ' w h₁ h₂ hi hj
      exact ⟨e,congrArg (fun a : ℂ => a^2) e⟩
    have a := marked b hb
    have sky := (hcal b hb).1
    rw [← same b hb] at sky
    exact ⟨root,(a.2.2 root).1,centres _ sky a.1 (a.2.2 root).2⟩
  obtain ⟨W,hw,ow,z⟩ := _root_.mem_nhds_iff.mp (Filter.Eventually.and
    (op.eventually_mem hp) geom.2.2.1)
  have wp : W ⊆ P := fun _ h => (hw h).1
  have strip (μ : D × MPt) (hμ : μ ∈ W) (β : P1P1Chart) (w) (i) :
      inChart μ β w i ↔ AtlasInChart (s.O μ.1) (Q μ β.1 β.2 w) i := by
    have hb := (subP _ (wp hμ)).1
    dsimp only [inChart]
    rw [same _ hb]
    change AtlasInChart (S μ.1).O (Q μ β.1 β.2 w) i ↔ _
    rw [(hs _ hb).2.1]
  refine ⟨W,ow,z,wp,?_⟩
  intro B cb hb X₀
  let patch := fun i (μ : D × MPt) => (O μ.1).modPatch i
  let coord := fun t : (D × MPt) × H3ModQ => (t.1,(t.2 0,t.2 1))
  have ct : Continuous coord :=
    continuous_fst.prodMk (((continuous_apply 0).comp continuous_snd).prodMk
      ((continuous_apply 1).comp continuous_snd))
  have lc (i) (μ : D × MPt) (hμ : μ ∈ W) :
      ∀ᶠ ν in 𝓝 μ, patch i ν = patch i μ :=
    (continuous_fst.tendsto μ).eventually (loc i _ (subP μ (wp hμ)).1)
  have ox (i) : IsOpen (X₀ i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have tW : t.1 ∈ W := ht.1
    let β := patch i t.1
    have hq : inChart t.1 β (t.2 0,t.2 1) i := ht.2.2
    have hj := (hw tW).2.2.2.2 β.1 β.2 (t.2 0,t.2 1) i ((strip _ tW _ _ _).mp hq)
    have hc := (ct.tendsto t).eventually hj.1.1
    filter_upwards [(continuous_fst.tendsto t).eventually (ow.eventually_mem tW),
      (continuous_fst.tendsto t).eventually (lc i _ tW),hc] with y hy hp' hchart
    refine ⟨hy,one_ne_zero,?_⟩
    change inChart y.1 (patch i y.1) (y.2 0,y.2 1) i
    rw [hp']
    exact (strip y.1 hy β _ _).mpr hchart
  have cov (μ) (hμ : μ ∈ B ×ˢ ({0} : Set MPt)) (β : P1P1Chart) (w : ℂ × ℂ) :
      ∃ i, ∃ u : H3ModQ, (μ,u) ∈ X₀ i ∧
        P1P1Same β.1 β.2 w (patch i μ).1 (patch i μ).2 (u 0,u 1) := by
    rcases μ with ⟨b,x⟩
    obtain ⟨h₁,h₂⟩ := hμ
    change x = 0 at h₂
    subst x
    have hW := hb b h₁
    have hm := (marked b (subP _ (wp hW)).1).1
    obtain ⟨i,hx,hy,hi⟩ := hm.2.2.2.1 β.1 β.2 w
    let y := p1p1Coord β ((O b).modPatch i) w
    exact ⟨i,![y.1,y.2],⟨hW,one_ne_zero,hi⟩,cs_fact hx,cs_fact hy⟩
  obtain ⟨n,ref,σ,K,r,hr,hK,cover,compact,all⟩ :=
    stars _ X₀ patch (cb.prod isCompact_singleton) ox
      (fun i p _ hp' => lc i p hp'.1) cov
  refine ⟨n,ref,σ,K,r,hr,hK,cover,compact,all,?_⟩
  intro X square move root edge
  constructor
  · intro a
    refine ⟨(hK a).1,fun _ h => ((hK a).2 _ h).1,ox _,?_,?_⟩
    · exact fun _ h => sq _ (wp h.1) _ _ h.2
    exact fun _ h => ⟨(subP _ (wp h.1)).2,h.2⟩
  intro a b p h₁ _ e
  let σ₀ := patch (ref a) p.1
  obtain ⟨af,nz⟩ := an p.1 (wp h₁.1) (ref a) (ref b) σ₀ (p.2 0,p.2 1)
    e.2.2.2.1 e.2.2.2.2.1
  refine ⟨?_,nz,rfl,rfl⟩
  have acoord : AnalyticAt ℂ coord p := by
    have ev (i : Fin 2) : AnalyticAt ℂ (fun y : H3ModQ => y i) p.2 :=
      (ContinuousLinearMap.proj (R := ℂ) i : H3ModQ →L[ℂ] ℂ).analyticAt p.2
    exact analyticAt_fst.prod (((ev 0).comp analyticAt_snd).prod ((ev 1).comp analyticAt_snd))
  apply (af.comp_of_eq acoord rfl).congr
  filter_upwards [(continuous_fst.tendsto p).eventually (lc (ref a) _ h₁.1)] with y hy
  change f (ref a) (ref b) y.1 σ₀ (y.2 0,y.2 1) =
    f (ref a) (ref b) y.1 (patch (ref a) y.1) (y.2 0,y.2 1)
  rw [hy]


end ProjectiveTwistorEinsteinGerms.Cards
end
