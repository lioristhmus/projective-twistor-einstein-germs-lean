module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_family_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_parameter_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_background_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_joint_compact_germ_registration_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

theorem S_7_1_ordinary_family_einstein_v1_v1
    (HJ : T_7_1_ordinary_parameter_metric_v1) (HE : T_7_1_ordinary_background_einstein)
    (HU : T_7_1_physical_scale_unique) (HR : T_2_4_joint_compact_germ_registration_v1) :
    T_7_1_ordinary_family_einstein_v1 := by
  intro k ι Ω W h K hK hne hKΩ
  obtain ⟨V,r,g,hV,hKV,hVΩ,hr,hg,hs,ht⟩ := HJ W h K hK hKΩ
  let L := fun p => markScalarCurvature (g p) / 4
  have label (p) (hp : p ∈ V) : IsOrdinaryTuple (L p) (W p) := by
    have ht0 := h.2.1 p (hVΩ hp)
    obtain ⟨g',Λ,hg',hl,hΛ,_⟩ := HE.1 ht0
    have e : Λ = L p := hΛ.trans
      (congrArg (fun c : ℂ => c / 4) (HU.1 ht0 hg' (hs p hp).1).2.2.2.2)
    exact ⟨ht0,e ▸ hl⟩
  have he (p) (hp : p ∈ V) : IsMarkedEinsteinGerm (L p) (g p) :=
    ((HE.2.1 (label p hp)).2 _ (hs p hp).1).2.2.1
  obtain ⟨hL,U,r₁,δ,ρ,C,R,ha,hb,hcl,hcompact,h₁,hle,hdet,hC,hR,hrec,han⟩ :=
    HR V K r L g hV hK hne hKV hr hg he
  let a : GenerationInput k :=
    ⟨U,K,L,fun p => germInput (L p) (g p) δ ρ, fun _ _ => 1, fun _ _ => 1⟩
  have hUV : U ⊆ V := subset_closure.trans hcl
  have hsub : U ×ˢ ball (0 : MPt) r₁ ⊆ V ×ˢ ball (0 : MPt) r :=
    fun _ hx => ⟨hUV hx.1,ball_subset_ball hle hx.2⟩
  refine ⟨a,r₁,g,ha,hb,rfl,hcl.trans hVΩ,hcompact,h₁,fun p hp => hL p (hUV hp),
    fun i j y hy => hg i j y (hsub hy),fun i j n y hy => ht i j n y (hsub hy),
    hdet,?_,C,R,hC,hR,fun p hp n => ((hrec p hp).2.2 n).1,fun n b j => (han n b j).1⟩
  intro p hp
  have hp' := hUV hp
  obtain ⟨hscale,huniq⟩ := hs p hp'
  have hz := label p hp'
  obtain ⟨_,_,hEin,_,hweyl,hminus⟩ := (HE.2.1 hz).2 _ hscale
  obtain ⟨hpos,hneg,_⟩ := hrec p hp
  refine ⟨hz,hscale,huniq,rfl,fun _ h' => HU.2 hz.1 h'.2 hz.2,hEin,hpos,hneg,?_,hweyl⟩
  intro n
  exact (congrFun hneg n).trans (hminus n)

end ProjectiveTwistorEinsteinGerms.Cards
end
