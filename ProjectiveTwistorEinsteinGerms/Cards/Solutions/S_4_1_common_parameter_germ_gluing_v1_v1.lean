module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_common_parameter_germ_gluing_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix


theorem S_4_1_common_parameter_germ_gluing_v1_v1 :
    T_4_1_common_parameter_germ_gluing_v1 := by
  classical
  intro k ι X _ _ Ω g h K hK hk
  let Y := GenerationParam k × X
  let good := fun (z : Y) (F : Y → ι → ℂ) =>
    ∃ (A : Set (GenerationParam k)) (r : ℝ), IsOpen A ∧ A ⊆ Ω ∧
      z ∈ A ×ˢ ball (0 : X) r ∧
      (∀ i, AnalyticOnNhd ℂ (fun w => F w i) (A ×ˢ ball (0 : X) r)) ∧
      ∀ p ∈ A, (fun x => F (p,x)) =ᶠ[𝓝 (0 : X)] g p
  let D := {z : Y | ∃ F, good z F}
  have hD : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨F,A,r,ho,hs,hz,ha,he⟩
    exact Filter.mem_of_superset ((ho.prod isOpen_ball).mem_nhds hz)
      (fun w hw => ⟨F,A,r,ho,hs,hw,ha,he⟩)
  have hKD : K ×ˢ ({0} : Set X) ⊆ D := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
    subst x
    obtain ⟨F,ha,he⟩ := h p (hk hp)
    obtain ⟨A,hA,B,hB,hs⟩ := mem_nhds_prod_iff.mp ha
    obtain ⟨A',hs',ho,hp'⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hA he)
    obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB
    exact ⟨F,A',r,ho,fun _ hq => (hs' hq).2.1,⟨hp',mem_ball_self hr⟩,
      fun i _ hs₀ => hs ⟨(hs' hs₀.1).1,hrB hs₀.2⟩ i,fun _ hq => (hs' hq).2.2⟩
  have heq (z : Y) (F L : Y → ι → ℂ) (hf : good z F) (hl : good z L) : F z = L z := by
    obtain ⟨A,r,_,_,⟨hA,hr⟩,ha,he⟩ := hf
    obtain ⟨B,t,_,_,⟨hB,ht⟩,hb,hf⟩ := hl
    let V := ball (0 : X) (min r t)
    have hv : z.2 ∈ V := mem_ball.mpr (lt_min (mem_ball.mp hr) (mem_ball.mp ht))
    have hv0 : (0 : X) ∈ V := mem_ball_self
      (lt_of_le_of_lt dist_nonneg (mem_ball.mp hv))
    funext i
    have hu : AnalyticOnNhd ℂ (fun x => F (z.1,x) i) V := by
      intro x hx
      exact (ha i (z.1,x) ⟨hA,ball_subset_ball (min_le_left r t) hx⟩).comp
        (analyticAt_const.prod analyticAt_id)
    have hw : AnalyticOnNhd ℂ (fun x => L (z.1,x) i) V := by
      intro x hx
      exact (hb i (z.1,x) ⟨hB,ball_subset_ball (min_le_right r t) hx⟩).comp
        (analyticAt_const.prod analyticAt_id)
    exact hu.eqOn_of_preconnected_of_eventuallyEq hw (convex_ball _ _).isPreconnected hv0
      (((he z.1 hA).trans (hf z.1 hB).symm).mono (fun _ hx => congrFun hx i)) hv
  let G := fun z : Y => if hz : z ∈ D then (Classical.choose hz) z else 0
  have agree (z : Y) (F : Y → ι → ℂ) (hf : good z F) : G z = F z := by
    have hz : z ∈ D := ⟨F,hf⟩
    simp only [G,dite_eq_left hz]
    exact heq z _ F (Classical.choose_spec hz) hf
  obtain ⟨U,V,hu,hv,hku,hv0,hsub⟩ :=
    generalized_tube_lemma hK isCompact_singleton hD hKD
  have hz0 : (0 : X) ∈ V := hv0 (Set.mem_singleton _)
  obtain ⟨r,hr,hrv⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hz0)
  refine ⟨U,r,G,hu,hku,?_,hr,?_,?_⟩
  · intro p hp
    obtain ⟨F,A,t,_,hs,hp',_⟩ := hsub
      (show (p,(0 : X)) ∈ U ×ˢ V from ⟨hp,hz0⟩)
    exact hs hp'.1
  · intro i z hz
    obtain ⟨F,A,t,ha,hs,hz',han,he⟩ := hsub
      (show z ∈ U ×ˢ V from ⟨hz.1,hrv hz.2⟩)
    apply (han i z hz').congr
    filter_upwards [(ha.prod isOpen_ball).mem_nhds hz'] with w hw
    exact congrFun (agree w F ⟨A,t,ha,hs,hw,han,he⟩).symm i
  · intro p hp
    obtain ⟨F,A,t,ha,hs,hp',han,he⟩ := hsub
      (show (p,(0 : X)) ∈ U ×ˢ V from ⟨hp,hz0⟩)
    refine Filter.EventuallyEq.trans ?_ (he p hp'.1)
    filter_upwards [isOpen_ball.mem_nhds hp'.2] with x hx
    exact agree _ _ ⟨A,t,ha,hs,⟨hp'.1,hx⟩,han,he⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
