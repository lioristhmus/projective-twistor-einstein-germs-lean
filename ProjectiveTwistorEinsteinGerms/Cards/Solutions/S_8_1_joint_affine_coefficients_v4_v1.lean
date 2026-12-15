module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_affine_coefficients_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix




set_option maxHeartbeats 950000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

private theorem osa {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {f : P → ℂ} {p : P} (h : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f p := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) p hx

theorem S_8_1_joint_affine_coefficients_v4_v1
    (os : T_holo_osgood) (root : T_d_1_marked_density_frame_comparison) :
    T_8_1_joint_affine_coefficients_v4 := by
  intro k p y α β K τ σ hy ha hb hv hk ht hs h0
  obtain ⟨v,hv⟩ := hv
  let o := (p,y p)
  let H (t : GenerationParam k × R4Y) := α t.1 t.2 v
  let G (t : GenerationParam k × R4Y) := β t.1 (K t) (fderiv ℂ K t (0,v))
  have hH : AnalyticAt ℂ H o := by
    apply osa os
    exact ha.eventually_analyticAt.mono fun _ h => h.differentiableAt.clm_apply (differentiableAt_const v)
  have hG : AnalyticAt ℂ G o := by
    have hB : AnalyticAt ℂ (fun t => β t.1 (K t)) o :=
      hb.comp_of_eq (analyticAt_fst.prod hk) rfl
    apply osa os
    filter_upwards [hB.eventually_analyticAt,hk.fderiv.eventually_analyticAt] with t h1 h2
    exact h1.differentiableAt.clm_apply (h2.differentiableAt.clm_apply (differentiableAt_const _))
  let d (t : GenerationParam k × R4Y) := G t / H t
  have hd : AnalyticAt ℂ d o := hG.div hH hv
  have hd' : ∀ᶠ q in 𝓝 p, ∀ A : P81SourceComparison, A.IsContactAffine (α q) (β q) →
        y q ∈ A.ray.source →
        ((A.ray : R4Y → R4Y) =ᶠ[𝓝 (y q)] fun z => K (q,z)) →
        ∀ᶠ z in 𝓝 (y q), A.unit z = d (q,z) := by
    have δ : ∀ᶠ t in 𝓝 o, AnalyticAt ℂ K t ∧ H t ≠ 0 :=
      hk.eventually_analyticAt.and (hH.continuousAt.eventually_ne hv)
    have e : Tendsto (fun q => (q,y q)) (𝓝 p) (𝓝 o) :=
      continuousAt_id.prodMk hy
    filter_upwards [e.eventually δ.eventually_nhds] with q hq
    intro A hA hyA hK
    have eq : Tendsto (fun z => (q,z)) (𝓝 (y q)) (𝓝 (q,y q)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [eq.eventually hq,hK.eventuallyEq_nhds,
      A.ray.open_source.mem_nhds hyA] with z hz he hz'
    have hD := (hz.1.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right q z)).fderiv
    have eG : G (q,z) = A.unit z * H (q,z) := by
      have r := hA.2.2.2.2.2 z hz' v
      rw [he.eq_of_nhds,he.fderiv_eq] at r
      change (β q (K (q,z))) ((fderiv ℂ (K ∘ Prod.mk q) z) v) = _ at r
      rw [hD] at r
      exact r
    exact ((div_eq_iff hz.2).mpr eG).symm
  obtain ⟨A,hA,hp,e⟩ := h0
  have hn : d o ≠ 0 := by
    rw [show d o = A.unit (y p) from (hd'.self_of_nhds A hA hp e).self_of_nhds.symm]
    exact hA.2.2.2.2.1 _ hp
  refine ⟨d,fun t => σ t - (d t)⁻¹ * τ t,hd,hn,hs.sub ((hd.inv hn).mul ht),?_,?_⟩
  · filter_upwards [hd'] with q hq
    intro B hB hB' he he'
    filter_upwards [hq B hB hB' he,he'] with z hz hz'
    refine ⟨hz,?_⟩
    change (B.unit z)⁻¹ * τ (q,z) + B.shift z = σ (q,z) at hz'
    rw [← hz,← hz',add_sub_cancel_left]
  · intro r₀ hr
    have h : r₀ ≠ 0 := fun he => hn (by rw [← hr,he,zero_pow (by decide : 2 ≠ 0)])
    obtain ⟨r,a,b,c,e⟩ := root o d (fun _ => 1) r₀ hd analyticAt_const one_ne_zero h
      (by simpa only [mul_one] using hr)
    exact ⟨r,a,b,by simpa only [mul_one] using c,fun s h1 h2 h3 => e s h1 h2
      (by simpa only [mul_one] using h3)⟩

end ProjectiveTwistorEinsteinGerms.Cards
