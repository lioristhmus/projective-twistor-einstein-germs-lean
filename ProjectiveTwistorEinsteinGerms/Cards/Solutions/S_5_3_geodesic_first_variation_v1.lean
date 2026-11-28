module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_geodesic_first_variation
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private abbrev Param := Point × Point × ℂ
private def timeDir : Param := (0,0,1)

private theorem timeLine (x k : Point) (t : ℂ) :
    HasDerivAt (fun s : ℂ => ((x,k,s) : Param)) timeDir t :=
  (hasDerivAt_const t x).prodMk ((hasDerivAt_const t k).prodMk (hasDerivAt_id t))

private theorem mixed (x k : Point) (t : ℂ) (d : Param) (G U : Param → Point)
    (hg : AnalyticAt ℂ G (x,k,t))
    (hU : U =ᶠ[𝓝 (x,k,t)] fun q => fderiv ℂ G q timeDir) :
    HasDerivAt (fun s : ℂ => fderiv ℂ G (x,k,s) d) (fderiv ℂ U (x,k,t) d) t := by
  have hf := hg.fderiv.differentiableAt
  have h := (ContinuousLinearMap.apply ℂ Point d).hasFDerivAt.comp_hasDerivAt t
    (hf.hasFDerivAt.comp_hasDerivAt t (timeLine x k t))
  have he := (ContinuousLinearMap.apply ℂ Point timeDir).hasFDerivAt.comp (x,k,t) hf.hasFDerivAt
  have hv : fderiv ℂ U (x,k,t) d = fderiv ℂ (fderiv ℂ G) (x,k,t) d timeDir := by
    rw [hU.fderiv_eq]
    exact congrArg (fun c : Param →L[ℂ] Point => c d) he.fderiv
  rw [hv, ← (hg.contDiffAt (n := (⊤ : WithTop ℕ∞))).isSymmSndFDerivAt_of_omega timeDir d]
  exact h

theorem S_5_3_geodesic_first_variation_v1 : T_5_3_geodesic_first_variation := by
  intro g γ r K T hT flow han x k dx dk hx hk X V A d J L
  have ho : IsOpen (flowDom r K T) := by
    unfold flowDom
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hX : AnalyticOnNhd ℂ X (flowDom r K T) := han
  have vel (q : Param) (hq : q ∈ flowDom r K T) :
      HasDerivAt (γ q.1 q.2.1) (fderiv ℂ X q timeDir) q.2.2 := by
    have h := (hX q hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2.2 (timeLine q.1 q.2.1 q.2.2)
    exact h
  have evV (q : Param) (hq : q ∈ flowDom r K T) :
      V =ᶠ[𝓝 q] fun p => fderiv ℂ X p timeDir := by
    filter_upwards [ho.mem_nhds hq] with p hp using (vel p hp).deriv
  have hV : AnalyticOnNhd ℂ V (flowDom r K T) := by
    intro q hq
    exact (((ContinuousLinearMap.apply ℂ Point timeDir).analyticAt (fderiv ℂ X q)).comp (hX.fderiv q hq)).congr
      (evV q hq).symm
  have evA (q : Param) (hq : q ∈ flowDom r K T) :
      A =ᶠ[𝓝 q] fun p => fderiv ℂ V p timeDir := by
    filter_upwards [ho.mem_nhds hq] with p hp
    have h := (hV p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2.2 (timeLine p.1 p.2.1 p.2.2)
    exact ((flow.2 p.1 p.2.1 hp.1 hp.2.1).2.2 p.2.2 hp.2.2).unique h
  let line := fun e : ℂ => ((x+e•dx,k+e•dk,(0:ℂ)) : Param)
  have hd1 : HasDerivAt (fun e : ℂ => x+e•dx) dx 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const dx).const_add x
  have hd2 : HasDerivAt (fun e : ℂ => k+e•dk) dk 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const dk).const_add k
  have hl : HasDerivAt line d 0 := hd1.prodMk (hd2.prodMk (hasDerivAt_const 0 0))
  have eq0 : (x,k,(0:ℂ)) = line 0 := by simp [line]
  have h0 : (x,k,(0:ℂ)) ∈ flowDom r K T := ⟨hx,hk,by simpa using hT⟩
  have hev := hl.continuousAt.eventually_mem (ho.mem_nhds (eq0 ▸ h0))
  have heX : X ∘ line =ᶠ[𝓝 0] fun e => x+e•dx := by
    filter_upwards [hev] with e he using (flow.2 _ _ he.1 he.2.1).1
  have heV : V ∘ line =ᶠ[𝓝 0] fun e => k+e•dk := by
    filter_upwards [hev] with e he using (flow.2 _ _ he.1 he.2.1).2.1
  refine ⟨((hX _ h0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl eq0).unique
    (hd1.congr_of_eventuallyEq heX),
    ((hV _ h0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl eq0).unique
    (hd2.congr_of_eventuallyEq heV),?_⟩
  intro t ht
  have hm : (x,k,t) ∈ flowDom r K T := ⟨hx,hk,ht⟩
  exact ⟨mixed x k t d X V (hX _ hm) (evV _ hm),mixed x k t d V A (hV _ hm) (evA _ hm)⟩

end ProjectiveTwistorEinsteinGerms.Cards
