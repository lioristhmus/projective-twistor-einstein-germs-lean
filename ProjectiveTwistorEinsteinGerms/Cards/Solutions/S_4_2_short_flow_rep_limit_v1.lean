module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_flow_rep_limit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_rep_limits
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_2_short_flow_rep_limit_v1 (limits : T_4_2_short_rep_limits) :
    T_4_2_short_flow_rep_limit := by
  intro g F γ ρ₀ R K T r hf q u P A hq hk hu hA hrep
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,_,hvel,_⟩ := hf
  let G := fun b : Point × Point × ℂ => γ b.1 b.2.1 b.2.2
  let e : Point × Point × ℂ := (0,0,1)
  have heq (b : Point × Point × ℂ) (hb : b ∈ flowDom R K T) :
      deriv (γ b.1 b.2.1) b.2.2 = fderiv ℂ G b e := by
    exact ((ha _ hb).differentiableAt.hasFDerivAt.comp_hasDerivAt b.2.2
      ((hasDerivAt_const b.2.2 b.1).prodMk ((hasDerivAt_const b.2.2 b.2.1).prodMk
        (hasDerivAt_id b.2.2)))).deriv
  have ho : IsOpen (flowDom R K T) :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
       (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have he : ∀ᶠ n in atTop, u n ∈ flowDom R K T := hu (ho.mem_nhds hq)
  have hc : ContinuousAt (fun b => fderiv ℂ G b e) q :=
    ((ContinuousLinearMap.apply ℂ Point e).continuous.tendsto _).comp
      (ha.fderiv _ hq).continuousAt
  have hd : Tendsto (fun n => deriv (γ (u n).1 (u n).2.1) (u n).2.2) atTop
      (𝓝 (deriv (γ q.1 q.2.1) q.2.2)) := by
    rw [heq q hq]
    exact (hc.tendsto.comp hu).congr' (he.mono fun n hn => (heq (u n) hn).symm)
  have hn : deriv (γ q.1 q.2.1) q.2.2 ≠ 0 := by
    intro h
    have hv := (hvel q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2).1
    exact hk.not_ge (by simpa [h] using hv)
  exact limits g r P _ _ A _ _ hA ((ha _ hq).continuousAt.tendsto.comp hu) hd hn hrep
end ProjectiveTwistorEinsteinGerms.Cards
