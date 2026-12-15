module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_joint_traced_ray_return_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_traced_independent_ray_return_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_shared_ray_pencils_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_induced_isometry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

private lemma rayChain_comp {g h k : MetricField} {F G : MPt → MPt}
    (hf : IsFixedMarkIsometryVia F g h) (hg : IsFixedMarkIsometryVia G h k) :
    IsFixedMarkIsometryVia (G ∘ F) g k := by
  obtain ⟨af,zf,df,pf⟩ := hf
  obtain ⟨ag,zg,dg,pg⟩ := hg
  have dg' : HasFDerivAt G (ContinuousLinearMap.id ℂ MPt) (F 0) := zf.symm ▸ dg
  have d := dg'.comp (0 : MPt) df
  rw [ContinuousLinearMap.id_comp] at d
  refine ⟨ag.comp_of_eq af zf, (congrArg G zf).trans zg, d, ?_⟩
  have he := OriginalAnalyticFormalRealization.pullback_comp_germ F G k af zf ag
  have hp := OriginalAnalyticFormalRealization.pullback_congr_germ F
    (ActualNonlinearMetricPullback.pullback G k) h af zf pg
  exact he.trans (hp.trans pf)

private lemma rayChain_id (g : MetricField) : IsFixedMarkIsometryVia id g g :=
  ⟨analyticAt_id, rfl, hasFDerivAt_id (0 : MPt),
   OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id id g
     (Eventually.of_forall (fun _ => rfl))⟩

private lemma rayChain_unique (compare : T_8_1_prop81_contact_affine_comparison_v1)
    {ι κ : Type} [Fintype ι] [Fintype κ] {l : ℂ} {S : RayTuple ι} {T : RayTuple κ}
    {g h : MetricField} (hs : IsRayObjectT l S) (ht : IsRayObjectT l T)
    (hr : RayRecoversT S g) (hr' : RayRecoversT T h)
    (hp : germPlusRecord l g = germPlusRecord l h)
    (hm : germMinusRecord l g = germMinusRecord l h)
    {F G : MPt → MPt} (hf : IsFixedMarkIsometryVia F g h) (hg : IsFixedMarkIsometryVia G g h) :
    F =ᶠ[𝓝 (0 : MPt)] G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ :=
    compare.1 l ι κ inferInstance inferInstance S T hs ht g h hr hr' hp hm
  exact (hu _ hf).trans (hu _ hg).symm

private lemma rayChain_restrict {k : ℕ} {ι : Type} {Ω U : Set (GenerationParam k)}
    {L : GenerationParam k → ℂ} {S : GenerationParam k → RayTuple ι}
    (h : IsIndependentRayFamilyV4 Ω L S) (ho : IsOpen U) (hs : U ⊆ Ω) :
    IsIndependentRayFamilyV4 U L S :=
  ⟨ho,fun p hp => h.2.1 p (hs hp),fun p hp => h.2.2.1 p (hs hp),
    fun p hp => h.2.2.2 p (hs hp)⟩

/-- Use the same recovered input throughout. The comparison with the Cartan
metric is the one carried by the traced tuple. Marked uniqueness gives the
physical triangles and promotes fixed-base faithfulness to germ uniqueness.
For joint comparison use this tuple as source and adjoin the original
independent family to the other targets before choosing any windows. -/
theorem S_2_4_joint_traced_ray_return_v5_v1
    (returned : T_2_4_traced_independent_ray_return_v5)
    (shared : T_8_1_shared_ray_pencils_v5)
    (compare : T_8_1_prop81_contact_affine_comparison_v1)
    (induced : T_4_3_ray_comparison_induced_isometry) :
    T_2_4_joint_traced_ray_return_v5 := by
  intro P src k ι _ Ω L S hS K hK hne hsub
  obtain ⟨a,g,r,C,R,ha,hbound,heK,heL,hcl,hcomp,hr,hC,hR,hg,hmetric,hrec,hjoint,hphysical,
    hreq,htraced⟩ := returned P src S hS K hK hne hsub
  refine ⟨a,g,r,C,R,ha,hbound,heK,heL,hcl,hcomp,hr,hC,hR,hg,hmetric,hrec,hjoint,hphysical,
    hreq,?_⟩
  intro req B T
  obtain ⟨hret,hnb,hT,hform,hmatch,hroot⟩ := htraced req
  refine ⟨hret,hnb,hT,hform,hmatch,hroot,?_,?_⟩
  · intro q hq W c
    have hqa := hnb hq
    have hsq := hS.2.2.1 q (hcl (subset_closure hqa))
    have htq := hT.2.2.1 q hq
    obtain ⟨_,hs,_,hsp,hsm,_⟩ := hrec q hqa
    obtain ⟨m,ht,_,he,hc,_,_,_,_,hp,hm,_,_,maps⟩ := (hmatch q hq).1.2.2.2
    rw [heL] at he hp hm maps
    have hw : IsCartanGenerationWitness P a W := req.witness.2.2.2.2.1
    obtain ⟨_,_,_,_,_,hwq⟩ := (hphysical P).2 W hw q hqa
    obtain ⟨_,hwr,hwm,hwp,hwmin,_⟩ := hwq.self_of_nhds
    refine ⟨m,ht,he,hp.trans hsp,hm.trans hsm,hc,?_,?_⟩
    · obtain ⟨⟨h,hh,hih⟩,⟨j,hj,hij⟩,_⟩ := maps ι inferInstance (S q) hsq (g q) hs hsp.symm hsm.symm
      exact ⟨h,j,hh,hj,hih,hij⟩
    intro ν _ D d hd hrd hdp hdm
    have ep := hdp.trans hsp.symm
    have em := hdm.trans hsm.symm
    obtain ⟨⟨h₀,hh₀,_⟩,⟨j₀,hj₀,_⟩,_,_,faith,back⟩ :=
      maps ν inferInstance D hd d hrd ep em
    refine ⟨⟨h₀,hh₀⟩,⟨j₀,hj₀⟩,?_⟩
    intro h j hh hj
    have fw := induced (L q) K5Chart inferInstance (T q) htq ν inferInstance D hd m d ht hrd
    have bw := induced (L q) ν inferInstance D hd K5Chart inferInstance (T q) htq d m hrd ht
    have ih := fw h hh
    have ij := bw j hj
    have e₁ := hp.trans ep.symm
    have e₂ := hm.trans em.symm
    refine ⟨fun h' hh' => faith h h' hh hh'
      (rayChain_unique compare htq hd ht hrd e₁ e₂ ih (fw h' hh')),
      fun j' hj' => back j j' hj hj'
      (rayChain_unique compare hd htq hrd ht e₁.symm e₂.symm ij (bw j' hj')),ih,ij,?_,?_,?_,?_⟩
    · exact rayChain_unique compare htq htq ht ht rfl rfl (rayChain_comp ih ij) (rayChain_id m)
    · exact rayChain_unique compare hd hd hrd hrd rfl rfl (rayChain_comp ij ih) (rayChain_id d)
    · intro f hf
      exact rayChain_unique compare hd hwr hrd hwm (ep.trans hwp.symm) (em.trans hwmin.symm)
        (rayChain_comp ij hc) hf
    · intro b hb
      exact rayChain_unique compare htq hd ht hrd e₁ e₂ (rayChain_comp hc hb) ih
  · intro A _ κ _ U E ho hu hE same hα hβ idx targets
    let instIdx : ∀ e, Fintype (idx e) := by
      intro e
      cases e with
      | none => exact (inferInstance : Fintype ι)
      | some e => exact (inferInstance : Fintype (κ e))
    have ht : IsIndependentRayFamilyV4 U L T := rayChain_restrict hT ho hu
    have allT : ∀ e, IsIndependentRayFamilyV4 U L (targets e) := by
      rintro (_|e)
      · exact rayChain_restrict hS ho ((hu.trans hnb).trans (subset_closure.trans hcl))
      · exact hE e
    have allα : ∀ e, ∀ p ∈ U, ∀ b c z i, r4Sees (targets e p) 0 b c z i →
        AnalyticAt ℂ (fun w : R4Base k × R4Z =>
          r4Alpha (targets e w.1.1) i (r4Chart (targets e) b c i w)) ((p,0),z) := by
      rintro (_|e)
      · exact hα
      · exact hβ e
    refine shared T targets ht allT (fun p h => hform p (hu h)) allα ?_
    intro e q hq
    obtain ⟨m,hs,hm,hp,hn⟩ := (hmatch q (hu hq)).2
    right
    cases e with
    | none => exact ⟨m,g q,hm,hs,hp.symm,hn.symm⟩
    | some e =>
      obtain ⟨d,hd,ep,en⟩ := same e q hq
      exact ⟨m,d,hm,hd,hp.symm.trans ep.symm,hn.symm.trans en.symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
