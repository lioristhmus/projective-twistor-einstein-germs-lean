module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_contact_levi_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_levi_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_contact_levi_transition_v1 (chain : T_4_2_sky_levi_chain)
    (smooth : T_4_2_holo_map_smooth_germ) :
    T_4_2_contact_levi_transition := by
  intro ι U O φ α c atlas contact i j p hp u v hu hv
  obtain ⟨openU,openO,_,hφ,mapO,_⟩ := atlas
  obtain ⟨line,hα,_,_,tr⟩ := contact
  have nh : ∀ᶠ y in 𝓝 p, y ∈ O i j := (openO i j).1.mem_nhds hp
  have d := smooth _ _ (φ i j) p (nh.mono fun y hy => (hφ i j).differentiableAt ((openO i j).1.mem_nhds hy)) 2
  have di := (hα i).differentiableAt ((openU i).mem_nhds ((openO i j).2 hp))
  have dj := (hα j).differentiableAt ((openU j).mem_nhds ((openO j i).2 (mapO i j hp)))
  have dc := (line.1 i j).differentiableAt nh
  have eval (w h : Fin 5 → ℂ) (hw : α i p w = 0) :
      fderiv ℂ (fun t => α j (φ i j t) (fderiv ℂ (φ i j) t w)) p h =
        c i j p * fderiv ℂ (α i) p h w := by
    have eq : (fun t => α j (φ i j t) (fderiv ℂ (φ i j) t w)) =ᶠ[𝓝 p]
        (fun t => c i j t * α i t w) := nh.mono fun t ht => tr i j t ht w
    have D := dc.hasFDerivAt.fun_mul (di.hasFDerivAt.clm_apply (hasFDerivAt_const w p))
    rw [eq.fderiv_eq,D.fderiv]
    simp [hw]
  rw [chain _ _ _ p d dj u v,eval v u hv,eval u v hu]
  simp only [formDeriv,mul_sub]

end ProjectiveTwistorEinsteinGerms.Cards
