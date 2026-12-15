module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_refined_incidence_stars_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_whole_sky_stars_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter Topology
open scoped Matrix

theorem S_h_3_refined_incidence_stars_v5_v1
    (stars : T_h_3_whole_sky_stars_v5) : T_h_3_refined_incidence_stars_v5 := by
  classical
  intro D ι _ _ _ W B O R cb lc X₀ old γ lab dom odom hit
  obtain ⟨n,ref,σ,K,r,hr,hK,cov,_,_,parents,fields⟩ := old
  let A := {p : Fin n × γ // ref p.1 = lab p.2}
  let lab' (a : A) := lab a.1.2
  let X (a : A) := X₀ (lab' a) ∩ dom a.1.2
  let patch (a : A) (p : D × MPt) := (O p.1).modPatch (lab' a)
  have o (a : A) : IsOpen (X a) := by
    have h : IsOpen (X₀ (ref a.1.1)) := (parents a.1.1).2.2.1
    rw [a.property] at h
    exact h.inter (odom _)
  have lc' (a : A) (p) (u : H3ModQ) (h : (p,u) ∈ X a) :
      ∀ᶠ p' in 𝓝 p, patch a p' = patch a p :=
    (continuous_fst.tendsto p).eventually (lc (lab' a) p h.1.1)
  have full (p) (hp : p ∈ B ×ˢ ({0} : Set MPt)) (β : P1P1Chart) w :
      ∃ a, ∃ u : H3ModQ, (p,u) ∈ X a ∧ P1P1Same β.1 β.2 w
        (patch a p).1 (patch a p).2 (u 0,u 1) := by
    rcases p with ⟨b,x⟩
    have hx : x = 0 := hp.2
    subst x
    obtain ⟨a,u,m,h⟩ := cov _ hp β w
    obtain ⟨hc,hp'⟩ := (hK a).2 _ (h (mem_closedBall_self hr.le))
    obtain ⟨j,hj,hdom⟩ := hit b hp.1 _ u hc
    refine ⟨⟨(a,j),hj.symm⟩,u,⟨?_,hdom⟩,?_⟩
    · change ((b,0),u) ∈ X₀ (lab j)
      rw [hj]
      exact hc
    · change P1P1Same _ _ _ ((O b).modPatch (lab j)).1 ((O b).modPatch (lab j)).2 _
      rw [hj]
      change (O b).modPatch (ref a) = σ a at hp'
      rw [hp']
      exact m
  obtain ⟨m,j,ρ,C,t,ht,con,cover,comp,joint⟩ :=
    stars _ X patch (cb.prod isCompact_singleton) o lc' full
  let l (a : Fin m) := (j a).1.2
  let pr (a : Fin m) := (j a).1.1
  have eq (a) : ref (pr a) = lab (l a) := (j a).property
  refine ⟨m,l,ρ,C,t,ht,?_,cover,comp,joint,?_,?_⟩
  · intro a
    refine ⟨(con a).1,?_⟩
    intro p h
    obtain ⟨⟨old',new'⟩,labels⟩ := (con a).2 _ h
    exact ⟨new',old',labels⟩
  · intro a
    obtain ⟨_,_,_,an,base⟩ := parents (pr a)
    dsimp only at an base
    rw [eq a] at an base
    exact ⟨(con a).1,fun _ h => ((con a).2 _ h).1,o _,an.mono inter_subset_left,
      fun p hp => base p hp.1⟩
  · intro a b p hp hpm he
    have f := fields (pr a) (pr b)
    dsimp only at f
    rw [eq a,eq b] at f
    exact f p hp.1 hpm.1 he

end ProjectiveTwistorEinsteinGerms.Cards
end
