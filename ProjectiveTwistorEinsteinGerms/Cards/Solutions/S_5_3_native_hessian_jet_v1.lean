module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

theorem S_5_3_native_hessian_jet_v1.main (nativeAngleHessian_eq_joint : T_5_3_native_hessian_joint) (nativeAngleHessian_congr : T_5_3_native_hessian_congr) (commute : T_6_amp_coeff_spatial_deriv) (read : T_6_jet_coeff_trunc_formula) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : ℕ) (V : Set (E × K5Dir)) {r : ℝ} (hr : 0 < r) (openV : IsOpen V)
    (G H : ℂ × (E × K5Dir) → ℂ)
    (gA : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ V))
    (hA : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ V))
    (same : ∀ u ∈ V, jetTrunc N (fun ε => G (ε,u)) = jetTrunc N (fun ε => H (ε,u)))
    (p : E × K5Dir) (hp : p ∈ V) (a b : Fin 2) :
    jetTrunc N (fun ε => nativeAngleHessian (fun q => G (ε,p.1,q)) p.2 a b) =
      jetTrunc N (fun ε => nativeAngleHessian (fun q => H (ε,p.1,q)) p.2 a b) := by
  let X := fun ε => nativeAngleHessian (fun q => G (ε,p.1,q)) p.2 a b
  let Y := fun ε => nativeAngleHessian (fun q => H (ε,p.1,q)) p.2 a b
  change jetTrunc N X = jetTrunc N Y
  have inside (ε : ℂ) (hε : ε ∈ Metric.ball (0 : ℂ) r) (K : ℂ × (E × K5Dir) → ℂ)
      (kA : AnalyticOnNhd ℂ K (Metric.ball (0 : ℂ) r ×ˢ V)) : AnalyticAt ℂ (fun u => K (ε,u)) p :=
    (kA (ε,p) ⟨hε,hp⟩).comp (f := fun u : E × K5Dir => (ε,u)) (analyticAt_const.prod analyticAt_id)
  have fromHess (K : ℂ × (E × K5Dir) → ℂ)
      (kA : AnalyticOnNhd ℂ K (Metric.ball (0 : ℂ) r ×ˢ V)) (k : ℕ) :
      ampTaylorCoeff (fun ε => nativeAngleHessian (fun q => K (ε,p.1,q)) p.2 a b) k =
        iteratedFDeriv ℂ 2 (fun u => ampTaylorCoeff (fun ε => K (ε,u)) k) p
          ![jointAngleVector a,jointAngleVector b] := by
    rw [(commute (E × K5Dir) V r K openV hr kA).2 k 2 p hp]
    have he : (fun ε => nativeAngleHessian (fun q => K (ε,p.1,q)) p.2 a b) =ᶠ[𝓝 0]
        fun ε => iteratedFDeriv ℂ 2 (fun u => K (ε,u)) p ![jointAngleVector a,jointAngleVector b] := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε hε
      exact nativeAngleHessian_eq_joint (fun u => K (ε,u)) p (inside ε hε K kA) a b
    unfold ampTaylorCoeff
    rw [Filter.EventuallyEq.iteratedDeriv_eq k he]
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have bound : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have retained (f : ℂ → ℂ) : jetCoeff N (jetTrunc N f) k = ampTaylorCoeff f k := by
    rw [read N f k,ite_eq_left bound]
  have coefficient : (fun u => ampTaylorCoeff (fun ε => G (ε,u)) k) =ᶠ[𝓝 p]
      fun u => ampTaylorCoeff (fun ε => H (ε,u)) k := by
    filter_upwards [openV.mem_nhds hp] with u hu
    have c := congrArg (fun J => jetCoeff N J k) (same u hu)
    simpa only [retained] using c
  have eq : ampTaylorCoeff X k = ampTaylorCoeff Y k := by
    change ampTaylorCoeff (fun ε => nativeAngleHessian (fun q => G (ε,p.1,q)) p.2 a b) k =
      ampTaylorCoeff (fun ε => nativeAngleHessian (fun q => H (ε,p.1,q)) p.2 a b) k
    rw [fromHess G gA,fromHess H hA]
    let g := fun u => ampTaylorCoeff (fun ε => G (ε,u)) k
    let h := fun u => ampTaylorCoeff (fun ε => H (ε,u)) k
    have ag := (commute (E × K5Dir) V r G openV hr gA).1 k p hp
    have ah := (commute (E × K5Dir) V r H openV hr hA).1 k p hp
    rw [← nativeAngleHessian_eq_joint g p ag a b,← nativeAngleHessian_eq_joint h p ah a b]
    have ins : ContinuousAt (fun q : K5Dir => (p.1,q)) p.2 := continuousAt_const.prodMk continuousAt_id
    have slice : (fun q => g (p.1,q)) =ᶠ[𝓝 p.2] fun q => h (p.1,q) := ins.tendsto.eventually coefficient
    exact nativeAngleHessian_congr slice a b
  rw [eq]

theorem S_5_3_native_hessian_jet_v1 (h1 : T_5_3_native_hessian_joint) (h2 : T_5_3_native_hessian_congr) (h3 : T_6_amp_coeff_spatial_deriv) (h4 : T_6_jet_coeff_trunc_formula) : T_5_3_native_hessian_jet :=
  @S_5_3_native_hessian_jet_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
