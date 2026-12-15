module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_family_flow_component
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_family_flow_component_v1 (hC : T_holo_contDiffOn) : T_4_3_family_flow_component := by
  intro g γ R K T hf hT x k y₀ p hx hk hnear H
  let L := fun u : (Fin 5 → ℂ) × ℂ => (x u.1,k u.1,u.2)
  let u₀ := (y₀,(0 : ℂ))
  let flow := fun u : Point × Point × ℂ => γ u.1 u.2.1 u.2.2
  let ev : Point →L[ℂ] ℂ := ContinuousLinearMap.proj p
  have hdom : IsOpen (flowDom R K T) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hL : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ L u := by
    filter_upwards [(continuous_fst.continuousAt (x := u₀)).tendsto.eventually hnear] with u h
    exact (h.1.comp u differentiableAt_fst).prodMk ((h.2.comp u differentiableAt_fst).prodMk differentiableAt_snd)
  have hl₀ : L u₀ ∈ flowDom R K T := ⟨hx,hk,by simpa only [L,u₀,norm_zero] using hT⟩
  have hmem := hL.self_of_nhds.continuousAt.tendsto.eventually (hdom.mem_nhds hl₀)
  have hd : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ H u := by
    filter_upwards [hL,hmem] with u h hu
    have df : DifferentiableAt ℂ flow (L u) := hf.1.differentiableAt (hdom.mem_nhds hu)
    exact ev.differentiableAt.comp u (df.comp u h)
  obtain ⟨N,hN,ho,h₀⟩ := eventually_nhds_iff.mp hd
  have hc := (hC _ N H ho (fun u hu => (hN u hu).differentiableWithinAt) 1).contDiffAt (ho.mem_nhds h₀)
  have hh := hf.2 (x y₀) (k y₀) hx hk
  have dflow : DifferentiableAt ℂ flow (L u₀) := hf.1.differentiableAt (hdom.mem_nhds hl₀)
  let Z := fun t : ℂ => (x y₀,k y₀,t)
  have dZ : DifferentiableAt ℂ Z 0 :=
    (differentiableAt_const (x y₀)).prodMk ((differentiableAt_const (k y₀)).prodMk differentiableAt_id)
  have dfZ : DifferentiableAt ℂ flow (Z 0) := dflow
  have ds := dfZ.comp (f := Z) 0 dZ
  change DifferentiableAt ℂ (γ (x y₀) (k y₀)) 0 at ds
  have hproj := (ev.hasFDerivAt.comp_hasDerivAt 0 ds.hasDerivAt).deriv
  refine ⟨?_,congrFun hh.1 p,?_⟩
  · exact_mod_cast hc
  · exact hproj.trans (congrFun hh.2.1 p)

end ProjectiveTwistorEinsteinGerms.Cards

