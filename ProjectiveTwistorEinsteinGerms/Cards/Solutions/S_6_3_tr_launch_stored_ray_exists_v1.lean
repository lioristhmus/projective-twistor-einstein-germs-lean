module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_launch_stored_ray_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_local_complex_time_flow
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields

open scoped Topology

private theorem tr_launchRayAngle_analyticAt (z : P9Pt) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayAngle v.2) ((0 : ℂ), z) := by
  have hangEq : ∀ z' : P9Pt, launchRayAngle z' = fun k => z' (![2, 4] k) := by
    intro z'
    funext k
    fin_cases k <;> simp [launchRayAngle]
  simp only [hangEq]
  exact AnalyticAt.pi (fun k => AnalyticAt.comp (g := fun w : P9Pt => w (![2, 4] k))
    (f := fun v : ℂ × P9Pt => v.2)
    ((ContinuousLinearMap.proj (![2, 4] k) : P9Pt →L[ℂ] ℂ).analyticAt _) analyticAt_snd)

private theorem tr_launchStoredRay_exists (tr_local_complex_time_flow : T_6_3_tr_local_complex_time_flow) {P : GenerationPresentation} {Y : ℂ → StoredRayTuple ℂ}
    {g : ℂ → MetricField} {i : K5Chart} {z : P9Pt}
    (hV : AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z), launchRayStart P (Y 0) i z))
    (hS : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) ((0 : ℂ), z)) :
    ∃ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ ∧
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (Y y.1) (g y.1) i y.2 ρ (X y.1 y.2)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ρ,
        AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X y.1 y.2.1 y.2.2) ((0 : ℂ), z, u) := by
  obtain ⟨R, hR, ρ, hρ, Xf, -, hXan, hXf⟩ := tr_local_complex_time_flow hV
  have hang := tr_launchRayAngle_analyticAt z
  have hq : AnalyticAt ℂ (fun v : ℂ × P9Pt => (v.1, launchRayAngle v.2)) ((0 : ℂ), z) :=
    analyticAt_fst.prod hang
  have hmemev : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      (v.1, launchRayAngle v.2) ∈ Metric.ball ((0 : ℂ), launchRayAngle z) R ∧
      launchRayStart P (Y v.1) i v.2 ∈ Metric.ball (launchRayStart P (Y 0) i z) (R / 2) :=
    Filter.inter_mem (hq.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hR))
      (hS.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hR)))
  refine ⟨ρ, fun ε z' u => Xf ((ε, launchRayAngle z'), launchRayStart P (Y ε) i z', u), hρ,
    ?_, ?_⟩
  · filter_upwards [hmemev] with v hv
    obtain ⟨h0, hd⟩ := hXf _ hv.1 _ hv.2
    unfold IsLaunchStoredRay
    exact ⟨h0, fun u hu => (hd u hu).1⟩
  · intro u hu
    have hin : (((0 : ℂ), launchRayAngle z), launchRayStart P (Y 0) i z, u) ∈
        Metric.ball ((0 : ℂ), launchRayAngle z) R ×ˢ
          (Metric.ball (launchRayStart P (Y 0) i z) (R / 2) ×ˢ Metric.ball (0 : ℂ) ρ) :=
      ⟨Metric.mem_ball_self hR, Metric.mem_ball_self (half_pos hR), hu⟩
    have e1 : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => (y.1, y.2.1)) ((0 : ℂ), z, u) :=
      analyticAt_fst.prod (AnalyticAt.comp (g := fun a : P9Pt × ℂ => a.1)
        (f := fun b : ℂ × P9Pt × ℂ => b.2) analyticAt_fst analyticAt_snd)
    have e2 : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => y.2.2) ((0 : ℂ), z, u) :=
      AnalyticAt.comp (g := fun a : P9Pt × ℂ => a.2) (f := fun b : ℂ × P9Pt × ℂ => b.2)
        analyticAt_snd analyticAt_snd
    have e3 : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => (y.1, launchRayAngle y.2.1))
        ((0 : ℂ), z, u) :=
      AnalyticAt.comp (g := fun v : ℂ × P9Pt => (v.1, launchRayAngle v.2))
        (f := fun y : ℂ × P9Pt × ℂ => (y.1, y.2.1)) hq e1
    have e4 : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => launchRayStart P (Y y.1) i y.2.1)
        ((0 : ℂ), z, u) :=
      AnalyticAt.comp (g := fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2)
        (f := fun y : ℂ × P9Pt × ℂ => (y.1, y.2.1)) hS e1
    exact AnalyticAt.comp (g := Xf)
      (f := fun y : ℂ × P9Pt × ℂ =>
        ((y.1, launchRayAngle y.2.1), launchRayStart P (Y y.1) i y.2.1, y.2.2))
      (hXan _ hin) (e3.prod (e4.prod e2))

/-- The card `T_6_3_tr_launch_stored_ray_exists`. -/
theorem S_6_3_tr_launch_stored_ray_exists_v1
    (h1 : T_6_3_tr_local_complex_time_flow) :
    T_6_3_tr_launch_stored_ray_exists := by
  unfold T_6_3_tr_launch_stored_ray_exists
  intro P Y g i z hV hS
  exact @tr_launchStoredRay_exists h1 P Y g i z hV hS

end ProjectiveTwistorEinsteinGerms.Cards
