module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_patch_domains
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_recenter_incidence_patch
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_incidence_patch_domains_v1 (hrec : T_4_3_recenter_incidence_patch) :
    T_4_3_incidence_patch_domains := by
  intro ι κ g U O φ α Q U' O' φ' α' Q' F lab P z hp i j s q f k
  have hz := (hrec ι κ g U O φ α Q U' O' φ' α' Q' F lab P).mem_nhds hp
  obtain ⟨_,he,hd,_,hi,hf,hk⟩ := hp
  let u₀ := ((0 : MPt),z)
  let y₀ := q u₀
  let Good := fun x : Fin 5 → ℂ => x ∈ U i ∧ DifferentiableAt ℂ f x ∧ f x ∈ U' j ∧
    k (f x) = x ∧ DifferentiableAt ℂ k (f x) ∧ (∀ᶠ w in 𝓝 (f x), f (k w) = w) ∧
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' j (f x) (fderiv ℂ f x v) = μ * α i x v
  have hG : ∀ᶠ x in 𝓝 y₀, Good x := by
    have ft : Tendsto f (𝓝 y₀) (𝓝 (f y₀)) := hf.self_of_nhds.2.2.1.continuousAt.tendsto
    filter_upwards [hf,ft.eventually hk.eventually_nhds] with x hx hback
    obtain ⟨hU,_,d,hl,hm,_,_,_,hc,_⟩ := hx
    exact ⟨hU,d,hm,hl,hback.self_of_nhds.1,hback.mono fun _ h => h.2.1,hc⟩
  obtain ⟨D,hD,Do,yD⟩ := eventually_nhds_iff.mp hG
  have hqe : q = fun u => (P.box u).1 := funext fun u => (congrArg Prod.fst (he u)).symm
  have dq : ContDiffAt ℂ 2 q u₀ := by rw [hqe]; exact hd.fst
  have hN : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ q u ∧ q u ∈ D ∧
      AtlasInChart O (Q u.1 s.1 s.2 u.2) i ∧
      IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P u.2 := by
    filter_upwards [dq.eventually (by decide),dq.continuousAt.tendsto.eventually (Do.mem_nhds yD),hi,
      (continuous_snd.continuousAt (x := u₀)).tendsto.eventually hz] with u du hum hu hval
    exact ⟨du.differentiableAt (by decide),hum,hu,hval⟩
  obtain ⟨N,hN,No,uN⟩ := eventually_nhds_iff.mp hN
  refine ⟨D,N,Do,fun x hx => (hD x hx).1,fun x hx => (hD x hx).2.1.differentiableWithinAt,
    fun x hx => (hD x hx).2.2,No,uN,fun u hu => (hN u hu).1.continuousAt.continuousWithinAt,?_⟩
  intro u hu
  exact ⟨(hN u hu).2.1,⟨(hN u hu).2.2.1,rfl⟩,(hN u hu).2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
