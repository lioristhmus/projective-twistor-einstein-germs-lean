module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_independent_ray_family_registration_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_ray_metric_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_common_parameter_germ_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_joint_compact_germ_registration_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology



private theorem recCongr {ι : Type} (s : RayTuple ι) (f g : MetricField)
    (e : g =ᶠ[𝓝 (0 : MPt)] f) (h : RayRecoversT s f) : RayRecoversT s g := by
  rcases s with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  obtain ⟨F,A,u,v,M,hF,hf⟩ := h
  exact ⟨F,A,u,v,M,hF,e.trans hf⟩

set_option maxHeartbeats 1500000 in
theorem S_4_3_independent_ray_family_registration_v4_v1
    (hr : T_4_3_joint_ray_metric_v4) (ha : T_4_3_ray_recognition)
    (glue : T_4_1_common_parameter_germ_gluing_v1)
    (hc : T_4_3_marked_einstein_germ_congr)
    (reg : T_2_4_joint_compact_germ_registration_v1) :
    T_4_3_independent_ray_family_registration_v4 := by
  classical
  intro k ι inst Ω L S h K hK ne sub
  have h0 (p) (hp : p ∈ Ω) := (ha (L p) ι inst (S p) (h.2.2.1 p hp)).1
  let g₀ (p) := if hp : p ∈ Ω then (h0 p hp).1.choose else (0 : MetricField)
  have hG (p) (hp : p ∈ Ω) : RayRecoversT (S p) (g₀ p) ∧ IsMarkedEinsteinGerm (L p) (g₀ p) := by
    simp only [g₀,dite_eq_left hp]
    exact (h0 p hp).1.choose_spec
  let J := FixedTangent.Index × FixedTangent.Index
  let H (p) (x) (a : J) := g₀ p x a.1 a.2
  have loc (p) (hp : p ∈ Ω) :
      ∃ F : R4Base k → J → ℂ,
        (∀ᶠ t in 𝓝 (p,(0 : MPt)), ∀ j, AnalyticAt ℂ (fun u => F u j) t) ∧
        ∀ᶠ q in 𝓝 p, q ∈ Ω ∧ (fun x => F (q,x)) =ᶠ[𝓝 (0 : MPt)] H q := by
    obtain ⟨g,hg,hq⟩ := hr S h p hp
    refine ⟨fun y a => g y.1 y.2 a.1 a.2,
      eventually_all.mpr (fun a => (hg a.1 a.2).eventually_analyticAt),?_⟩
    filter_upwards [hq,h.1.mem_nhds hp] with q hq' op
    refine ⟨op,?_⟩
    filter_upwards [hq'.2 (g₀ q) (hG q op).1] with x eq
    exact funext fun a => congrArg (fun m => m a.1 a.2) eq
  obtain ⟨U,r,f,ho,hKU,hUΩ,rp,af,eq⟩ := glue H loc K hK sub
  let g (p : GenerationParam k) (x : MPt) := Matrix.of fun i j => f (p,x) (i,j)
  have e (p) (hp : p ∈ U) : g p =ᶠ[𝓝 (0 : MPt)] g₀ p := by
    filter_upwards [eq p hp] with x ex
    exact Matrix.ext fun i j => congrFun ex (i,j)
  have ein (p) (hp : p ∈ U) : IsMarkedEinsteinGerm (L p) (g p) :=
    hc _ _ _ (e p hp) (hG p (hUΩ hp)).2
  obtain ⟨_,V,r₁,δ,ρ,C,R,h₁,h₂,cl,kc,pr,le,nd,pc,pR,rec₁,an⟩ :=
    reg U K r L g ho hK ne hKU rp (fun i j => af (i,j)) ein
  let a : GenerationInput k :=
    ⟨V,K,L,fun p => germInput (L p) (g p) δ ρ,fun _ _ => 1,fun _ _ => 1⟩
  have hvu : V ⊆ U := subset_closure.trans cl
  refine ⟨a,g,r₁,C,R,h₁,h₂,rfl,rfl,cl.trans hUΩ,kc,pr,pc,pR,
    fun i j t ht => af (i,j) t ⟨hvu ht.1,ball_subset_ball le ht.2⟩,nd,?_,an⟩
  intro p hp
  have hq := hvu hp
  have op := hUΩ hq
  have r0 := recCongr (S p) _ _ (e p hq) (hG p op).1
  exact ⟨ein p hq,r0,fun y hy => (h0 p op).2 _ _ r0 hy,rec₁ p hp⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
