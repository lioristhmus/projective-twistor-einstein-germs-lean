module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_contact_change_target_chart
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

theorem S_4_3_contact_change_target_chart_v1 : T_4_3_contact_change_target_chart := by
  intro κ U O φ α c ha hc f h y j A μ hd hs hμ he k hk
  obtain ⟨hj,eh⟩ := hs.self_of_nhds
  have hm : h y ∈ O j k := by
    have hji := ha.2.2.2.2.1 (f y).1 j hj
    have hback := ha.2.2.2.2.2.1 (f y).1 j (f y).2 hj
    change φ (f y).1 j (f y).2 = h y at eh
    rw [← eh]
    apply (ha.2.2.2.2.2.2.1 j (f y).1 k _ hji ?_).1
    rw [hback]
    exact hk
  have hn := hd.continuousAt.tendsto.eventually ((ha.2.1 j k).1.mem_nhds hm)
  have hloc : ∀ᶠ u in 𝓝 y, AtlasInChart O (f u) k ∧
      atlasCoord φ (f u) k = φ j k (h u) := by
    filter_upwards [hs,hn] with u su hu
    obtain ⟨hij,eij⟩ := su
    obtain ⟨hmem,hval⟩ := ha.2.2.2.2.2.2.1 (f u).1 j k (f u).2 hij (by rwa [eij])
    exact ⟨hmem,hval.symm.trans (congrArg (φ j k) eij)⟩
  have dφ := (ha.2.2.2.1 j k).differentiableAt ((ha.2.1 j k).1.mem_nhds hm)
  have dg := (dφ.comp y hd)
  have hcoord : (fun u => atlasCoord φ (f u) k) =ᶠ[𝓝 y] φ j k ∘ h := hloc.mono fun _ hx => hx.2
  have hlin := hc.1.2.2 j k j (h y) hm (ha.2.2.2.2.1 j k hm)
  have hcid := hc.1.2.1 j (h y) ((ha.2.1 j k).2 hm)
  have hu : c j k (h y) ≠ 0 := by
    intro hzero
    rw [hzero,mul_zero,hcid] at hlin
    exact zero_ne_one hlin
  refine ⟨⟨hloc.mono fun _ h' => h'.1,dg.congr_of_eventuallyEq hcoord⟩,mul_ne_zero hu hμ,?_⟩
  intro v
  rw [hloc.self_of_nhds.2,hcoord.fderiv_eq,(dφ.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
  change α k (φ j k (h y)) (fderiv ℂ (φ j k) (h y) (fderiv ℂ h y v)) = _
  rw [hc.2.2.2.2 j k (h y) hm,he,mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards

