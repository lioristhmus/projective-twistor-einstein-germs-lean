module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_chart_coherence_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology Matrix

private lemma hg_rigid
    (ray : T_4_2_b_ray_object_exists)
    (compare : T_8_1_prop81_contact_affine_comparison_v1)
    {l : ℂ} {g h : MetricField}
    (he : IsMarkedEinsteinGerm l g ∧ IsMarkedEinsteinGerm l h ∧
      germPlusRecord l h = germPlusRecord l g ∧ germMinusRecord l h = germMinusRecord l g)
    {f f' : MPt → MPt} (hf : IsFixedMarkIsometryVia f g h)
    (hf' : IsFixedMarkIsometryVia f' g h) :
    f =ᶠ[𝓝 (0 : MPt)] f' := by
  obtain ⟨ι,fi,A,ha,hr,_⟩ := ray l g he.1
  obtain ⟨κ,fk,D,hd,hs,_⟩ := ray l h he.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ := compare.1 l ι κ fi fk A D ha hd g h hr hs
    he.2.2.1.symm he.2.2.2.symm
  exact (hu _ hf).trans (hu _ hf').symm

private lemma hg_continue {r : ℝ} {f f' : MPt → MPt} (hr : 0 < r)
    (ha : ∀ x ∈ ball (0 : MPt) r, AnalyticAt ℂ f x ∧ AnalyticAt ℂ f' x)
    (he : f =ᶠ[𝓝 (0 : MPt)] f') : EqOn f f' (ball (0 : MPt) r) := by
  have h1 : AnalyticOnNhd ℂ f (ball (0 : MPt) r) := fun x hx => (ha x hx).1
  have h2 : AnalyticOnNhd ℂ f' (ball (0 : MPt) r) := fun x hx => (ha x hx).2
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2
    (convex_ball (0 : MPt) r).isPreconnected (mem_ball_self hr) he

theorem S_h_3_joint_chart_coherence_v5_v1
    (ray : T_4_2_b_ray_object_exists)
    (compare : T_8_1_prop81_contact_affine_comparison_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_3_joint_chart_coherence_v5 := by
  intro B _ _ Ω L g h he U r F G u su hr hf hfg V s F' G' v _sv hs hf' hfg'
  let R := min r s
  let A := (U ∩ V) ×ˢ ball (0 : MPt) R
  have hR : 0 < R := lt_min hr hs
  have hA : IsOpen A := (u.inter v).prod isOpen_ball
  have hU (p : B × MPt) (hp : p ∈ A) :=
    hfg p ⟨hp.1.1, ball_subset_ball (min_le_left r s) hp.2⟩
  have hV (p : B × MPt) (hp : p ∈ A) :=
    hfg' p ⟨hp.1.2, ball_subset_ball (min_le_right r s) hp.2⟩
  have agree (p : B × MPt) (hp : p ∈ A) : F p = F' p ∧ G p = G' p := by
    rcases p with ⟨b,x⟩
    have hz : (b,(0 : MPt)) ∈ A := ⟨hp.1,mem_ball_self hR⟩
    have hin (z : MPt) : AnalyticAt ℂ (fun y : MPt => (b,y)) z :=
      analyticAt_const.prod analyticAt_id
    have ef := hg_rigid ray compare (he b (su hp.1.1)) (hf b hp.1.1) (hf' b hp.1.2)
    have g0 : G (b,0) = 0 := by
      have hg : G (b,F (b,0)) = 0 := (hU _ hz).2.2.1
      have hf0 : F (b,0) = 0 := (hf b hp.1.1).2.1
      rwa [hf0] at hg
    have tg : Tendsto (fun t : MPt => G (b,t)) (𝓝 0) (𝓝 0) := by
      have ha : AnalyticAt ℂ (fun t : MPt => G (b,t)) 0 :=
        (hU _ hz).2.1.comp_of_eq (hin 0) rfl
      simpa only [g0] using ha.continuousAt.tendsto
    have eg : (fun t => G (b,t)) =ᶠ[𝓝 (0 : MPt)] fun t => G' (b,t) := by
      have hm : ∀ᶠ t in 𝓝 (0 : MPt), t ∈ ball (0 : MPt) R := isOpen_ball.mem_nhds (mem_ball_self hR)
      filter_upwards [hm,tg.eventually hm,tg.eventually ef] with t ht ht' hf0
      have hf1 : F' (b,G (b,t)) = t :=
        (show F (b,G (b,t)) = F' (b,G (b,t)) from hf0).symm.trans (hU (b,t) ⟨hp.1,ht⟩).2.2.2
      have hg : G' (b,F' (b,G (b,t))) = G (b,t) := (hV (b,G (b,t)) ⟨hp.1, ht'⟩).2.2.1
      rw [hf1] at hg
      exact hg.symm
    constructor
    · exact hg_continue hR (fun z hz' =>
        ⟨(hU (b,z) ⟨hp.1,hz'⟩).1.comp_of_eq (hin z) rfl,
         (hV (b,z) ⟨hp.1,hz'⟩).1.comp_of_eq (hin z) rfl⟩) ef hp.2
    · exact hg_continue hR (fun z hz' =>
        ⟨(hU (b,z) ⟨hp.1,hz'⟩).2.1.comp_of_eq (hin z) rfl,
         (hV (b,z) ⟨hp.1,hz'⟩).2.1.comp_of_eq (hin z) rfl⟩) eg hp.2
  intro y hy
  have hne : ∀ᶠ p in 𝓝 y, F p = F' p ∧ G p = G' p :=
    Filter.Eventually.mono (hA.mem_nhds hy) agree
  have ej := (jets (B × MPt) MPt MPt).2.1
  refine ⟨(agree y hy).1,(agree y hy).2,hne.mono (fun _ h => h.1),
    hne.mono (fun _ h => h.2), fun n =>
    ⟨ej n y F F' (hU _ hy).1 (hne.mono (fun _ h => h.1)),
     ej n y G G' (hU _ hy).2.1 (hne.mono (fun _ h => h.2))⟩,?_⟩
  intro X _ _ _ read ha n
  apply (jets (B × MPt) X MPt).2.1 n y _ _ ha
  filter_upwards [hne] with q hq
  rw [hq.1]

end ProjectiveTwistorEinsteinGerms.Cards
end
