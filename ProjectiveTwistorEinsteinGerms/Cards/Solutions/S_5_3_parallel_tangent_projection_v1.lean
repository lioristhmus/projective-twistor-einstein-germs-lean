module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_tangent_projection
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
open Metric
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private theorem slots (p : Index) :
    trIdx p ≠ 0 ∧ trIdx p ≠ 5 ∧ trUnIdx (trIdx p) = p := by
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem S_5_3_parallel_tangent_projection_v1 : T_5_3_parallel_tangent_projection := by
  intro g γ P R K T hp x k v hx hk U
  obtain ⟨h0,hd⟩ := hp.2 x k hx hk
  have u0 : U 0 = trTheta v := by simp only [U,h0,Matrix.one_mulVec]
  have init : trMu (U 0) = v := by
    rw [u0]
    funext i
    simp [trMu,trTheta,trVec,(slots i).1,(slots i).2.1,(slots i).2.2]
  refine ⟨init,?_⟩
  intro t ht
  have bottom (s : ℂ) (hs : ‖s‖ < T) : HasDerivAt (fun r => U r 5) 0 s := by
    simpa [U,trConn,trVec] using hasDerivAt_pi.mp (hd s hs (trTheta v)) 5
  have hT := lt_of_le_of_lt (norm_nonneg t) ht
  have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) T).isPreconnected
    (fun s hs => (bottom s (mem_ball_zero_iff.mp hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => (bottom s (mem_ball_zero_iff.mp hs)).deriv)
    (mem_ball_zero_iff.mpr ht) (Metric.mem_ball_self hT)
  have hr : U t 5 = 0 := hc.trans (by simp [u0,trTheta,trVec])
  refine ⟨hr,hasDerivAt_pi.mpr fun i => ?_⟩
  have e := hasDerivAt_pi.mp (hd t ht (trTheta v)) (trIdx i)
  change HasDerivAt (fun s => U s (trIdx i)) _ t at e
  simpa only [trConn,trVec,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,(slots i).1,(slots i).2.1,
    (slots i).2.2,ite_false,zero_div,zero_mul,show (P x k t).mulVec (trTheta v) = U t from rfl,
    hr,add_zero,zero_smul,trMu] using e

end ProjectiveTwistorEinsteinGerms.Cards
