module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_optical_agreement_of_rays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_family_side
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_column
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_optical_fundamental
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_clocked_optical_fundamental_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_native_hessian_along_rays
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- **The native optical agreement from the ray jet agreement.** -/
private theorem tp4_nativeOpticalAgreement_of_rays (tp4_native_family_side : T_5_3_native_optical_column → T_5_3_native_hessian_symmetric → T_5_3_native_clocked_hessian_analytic → T_5_3_native_clocked_optical_fundamental → T_6_3_tp4_native_family_side) (col : T_5_3_native_optical_column)
    (hsym : T_5_3_native_hessian_symmetric) (han : T_5_3_native_clocked_hessian_analytic)
    (fund : T_5_3_native_clocked_optical_fundamental)
    (fundJ : T_6_3_clocked_optical_fundamental_jets) (along : T_6_3_native_hessian_along_rays)
    {P : GenerationPresentation} {DF DB : GenerationDomains} (N : ℕ)
    {YF YB : ℂ → StoredRayTuple ℂ} {physF physB SF SB : ℂ → RayTuple K5Chart}
    {gF gB : ℂ → MetricField} (i : K5Chart) {z₀ : P9Pt}
    (inF : TP4SideInputs P DF YF physF SF gF i z₀)
    (inB : TP4SideInputs P DB YB physB SB gB i z₀)
    (hGJ : ∀ᶠ w in 𝓝 ((0 : MPt), launchRayAngle z₀),
      jetTrunc N (fun ε => YF ε (.graph i) w) = jetTrunc N (fun ε => YB ε (.graph i) w))
    (hRay : LaunchRayJetAgreement P N YF YB SF SB gF gB i z₀) :
    TP4NativeOpticalAgreement P N YF YB SF SB gF gB i z₀ := by
  obtain ⟨ρ, XF, XB, hρ, hev, hXa, hjet⟩ := hRay
  have hXaF := (hXa 0 (Metric.mem_ball_self hρ)).1
  have hXaB := (hXa 0 (Metric.mem_ball_self hρ)).2
  obtain ⟨hampF, hptF, hqF, hstF, hfF, hWF, amF, hOnF, hK1F, hs0F, hr0F, hαF⟩ := inF
  obtain ⟨hampB, hptB, hqB, hstB, hfB, hWB, amB, hOnB, hK1B, hs0B, hr0B, hαB⟩ := inB
  obtain ⟨⟨hX0F', -⟩, ⟨hX0B', -⟩, -, -⟩ := hev.self_of_nhds
  have hX0F : XF 0 z₀ 0 = launchRayStart P (YF 0) i z₀ := hX0F'
  have hX0B : XB 0 z₀ 0 = launchRayStart P (YB 0) i z₀ := hX0B'
  obtain ⟨rF, hrF, FF, hFFa, hFside⟩ := tp4_native_family_side col hsym han fund i hampF hptF hqF
    hstF hfF hWF amF hOnF hK1F hρ (hev.mono fun _ h => h.2.2.1) hs0F hX0F hXaF hr0F hαF
  obtain ⟨rB, hrB, FB, hFBa, hBside⟩ := tp4_native_family_side col hsym han fund i hampB hptB hqB
    hstB hfB hWB amB hOnB hK1B hρ (hev.mono fun _ h => h.2.2.2) hs0B hX0B hXaB hr0B hαB
  -- the graphs on a common box
  obtain ⟨r3, hr3, h3⟩ := Metric.eventually_nhds_iff.mp
    (hfF.eventually_analyticAt.and hfB.eventually_analyticAt)
  obtain ⟨r4, hr4, h4⟩ := Metric.eventually_nhds_iff.mp hGJ
  set r5 : ℝ := min r3 r4
  have hr5 : 0 < r5 := lt_min hr3 hr4
  set V' : Set (MPt × K5Dir) := Metric.ball ((0 : MPt), launchRayAngle z₀) r5
  have hGFa : AnalyticOnNhd ℂ (fun v : ℂ × (MPt × K5Dir) => YF v.1 (.graph i) v.2)
      (Metric.ball (0 : ℂ) r5 ×ˢ V') := by
    intro p hp
    refine (h3 ?_).1
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hp.1 (min_le_left _ _)) (lt_of_lt_of_le hp.2 (min_le_left _ _))
  have hGBa : AnalyticOnNhd ℂ (fun v : ℂ × (MPt × K5Dir) => YB v.1 (.graph i) v.2)
      (Metric.ball (0 : ℂ) r5 ×ˢ V') := by
    intro p hp
    refine (h3 ?_).2
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hp.1 (min_le_left _ _)) (lt_of_lt_of_le hp.2 (min_le_left _ _))
  have hGJ' : ∀ u ∈ V', jetTrunc N (fun ε => YF ε (.graph i) u) =
      jetTrunc N (fun ε => YB ε (.graph i) u) := fun u hu =>
    h4 (lt_of_lt_of_le hu (min_le_right _ _))
  -- the stored rays near `(0, z₀, 0)`
  have hX00 : XF 0 z₀ 0 = 0 := hX0F.trans hs0F
  have hevXF := hXaF.eventually_analyticAt
  have hevXB := hXaB.eventually_analyticAt
  have hcont : ContinuousAt (fun q : ℂ × P9Pt × ℂ => (XF q.1 q.2.1 q.2.2, launchRayAngle q.2.1))
      ((0 : ℂ), z₀, (0 : ℂ)) := by
    refine hXaF.continuousAt.prodMk ?_
    have hA : Continuous launchRayAngle := by
      refine continuous_pi fun k => ?_
      fin_cases k
      · exact continuous_apply 2
      · exact continuous_apply 4
    exact (hA.comp (continuous_fst.comp continuous_snd)).continuousAt
  have hV'mem : ∀ᶠ q : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)),
      (XF q.1 q.2.1 q.2.2, launchRayAngle q.2.1) ∈ V' := by
    have h : Tendsto (fun q : ℂ × P9Pt × ℂ => (XF q.1 q.2.1 q.2.2, launchRayAngle q.2.1))
        (𝓝 ((0 : ℂ), z₀, (0 : ℂ))) (𝓝 (XF 0 z₀ 0, launchRayAngle z₀)) := hcont.tendsto
    rw [hX00] at h
    exact h.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr5))
  obtain ⟨r6, hr6, h6⟩ := Metric.eventually_nhds_iff.mp (hevXF.and (hevXB.and hV'mem))
  obtain ⟨r7, hr7, h7⟩ := Metric.eventually_nhds_iff.mp hjet
  set r₀ : ℝ := min (min rF rB) (min (min ρ r6) r7)
  have hr₀ : 0 < r₀ := lt_min (lt_min hrF hrB) (lt_min (lt_min hρ hr6) hr7)
  have hr₀F : r₀ ≤ rF := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀B : r₀ ≤ rB := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀ρ : r₀ ≤ ρ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₀6 : r₀ ≤ r6 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀7 : r₀ ≤ r7 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Metric.ball (0 : ℂ) r₀, tp4T YF XF i, tp4T YB XB i, FF, FB, Metric.isOpen_ball,
    convex_ball (0 : ℂ) r₀, Metric.mem_ball_self hr₀, hFFa, hFBa, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds ((0 : ℂ), z₀) hr₀] with q hq
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right] at hq
    have hq1 : ‖q.1‖ < r₀ := lt_of_le_of_lt (le_max_left _ _) hq
    have hq2 : dist q.2 z₀ < r₀ := lt_of_le_of_lt (le_max_right _ _) hq
    exact ⟨(hFside r₀ hr₀ hr₀F q.1 q.2 hq1 hq2).1, (hBside r₀ hr₀ hr₀B q.1 q.2 hq1 hq2).1⟩
  · filter_upwards [Metric.ball_mem_nhds z₀ hr₀] with y hy
    have hy' : dist y z₀ < r₀ := hy
    intro t ht m n
    have hside : ∀ ε : ℂ, ‖ε‖ < r₀ →
        TP4NativeReads P (YF ε) (SF ε) (gF ε) i y (Metric.ball (0 : ℂ) r₀) (tp4T YF XF i ε y)
          (FF ε y) ∧ TP4NativeReads P (YB ε) (SB ε) (gB ε) i y (Metric.ball (0 : ℂ) r₀)
          (tp4T YB XB i ε y) (FB ε y) :=
      fun ε hε => ⟨(hFside r₀ hr₀ hr₀F ε y hε hy').1, (hBside r₀ hr₀ hr₀B ε y hε hy').1⟩
    have hεb : ∀ ε ∈ Metric.ball (0 : ℂ) r₀, ‖ε‖ < r₀ := fun ε hε => by
      simpa using hε
    -- the native graphs have equal jets on the ball
    have hTjet : ∀ t' ∈ Metric.ball (0 : ℂ) r₀, ∀ a b,
        jetTrunc N (fun ε => tp4T YF XF i ε y t' a b) =
          jetTrunc N (fun ε => tp4T YB XB i ε y t' a b) := by
      intro t' ht' a b
      have hpt : dist (((0 : ℂ), y, t') : ℂ × P9Pt × ℂ) ((0 : ℂ), z₀, (0 : ℂ)) < r6 := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self]
        refine max_lt (lt_of_lt_of_le hr₀ hr₀6) (max_lt (lt_of_lt_of_le hy' hr₀6) ?_)
        exact lt_of_lt_of_le (Metric.mem_ball.mp ht') hr₀6
      obtain ⟨haF, haB, hmem⟩ := h6 hpt
      have hxa : AnalyticAt ℂ (fun ε : ℂ => XF ε y t') 0 :=
        AnalyticAt.comp (g := fun q : ℂ × P9Pt × ℂ => XF q.1 q.2.1 q.2.2)
          (f := fun ε : ℂ => (ε, y, t')) haF (analyticAt_id.prod analyticAt_const)
      have hya : AnalyticAt ℂ (fun ε : ℂ => XB ε y t') 0 :=
        AnalyticAt.comp (g := fun q : ℂ × P9Pt × ℂ => XB q.1 q.2.1 q.2.2)
          (f := fun ε : ℂ => (ε, y, t')) haB (analyticAt_id.prod analyticAt_const)
      have hvec : jetTruncVec N (fun ε => XF ε y t') = jetTruncVec N (fun ε => XB ε y t') := by
        funext k
        exact h7 (lt_of_lt_of_le hy' hr₀7) t'
          (Metric.ball_subset_ball hr₀ρ ht') k
      exact along N V' hr5 Metric.isOpen_ball
        (fun v : ℂ × (MPt × K5Dir) => YF v.1 (.graph i) v.2)
        (fun v : ℂ × (MPt × K5Dir) => YB v.1 (.graph i) v.2) hGFa hGBa hGJ' (launchRayAngle y)
        (fun ε => XF ε y t') (fun ε => XB ε y t') hmem hxa hya hvec a b
    have hres := fundJ N hr₀ (Metric.ball (0 : ℂ) r₀) Metric.isOpen_ball
      (convex_ball (0 : ℂ) r₀).isPreconnected (Metric.mem_ball_self hr₀)
      (fun e : ℂ × ℂ => tp4T YF XF i e.1 y e.2) (fun e : ℂ × ℂ => tp4T YB XB i e.1 y e.2)
      (fun e : ℂ × ℂ => FF e.1 y e.2) (fun e : ℂ × ℂ => FB e.1 y e.2)
      (fun p hp => ((hFside r₀ hr₀ hr₀F p.1 y (hεb p.1 hp.1) hy').2 p.2 hp.2).1)
      (fun p hp => ((hBside r₀ hr₀ hr₀B p.1 y (hεb p.1 hp.1) hy').2 p.2 hp.2).1)
      (fun p hp => ((hFside r₀ hr₀ hr₀F p.1 y (hεb p.1 hp.1) hy').2 p.2 hp.2).2)
      (fun p hp => ((hBside r₀ hr₀ hr₀B p.1 y (hεb p.1 hp.1) hy').2 p.2 hp.2).2)
      (fun t' ht' => (hside 0 (by simpa using hr₀)).1.2.1 t' ht')
      (fun p hp => (hside p.1 (hεb p.1 hp.1)).1.2.1 p.2 hp.2)
      (fun p hp => (hside p.1 (hεb p.1 hp.1)).2.2.1 p.2 hp.2)
      (fun ε hε => (hside ε (hεb ε hε)).1.2.2.1)
      (fun ε hε => (hside ε (hεb ε hε)).2.2.2.1)
      hTjet ht
    exact congrFun (congrFun hres m) n

/-- The card `T_6_3_tp4_native_optical_agreement_of_rays`. -/
theorem S_6_3_tp4_native_optical_agreement_of_rays_v1
    (h1 : T_6_3_tp4_native_family_side)
    (h2 : T_5_3_native_optical_column)
    (h3 : T_5_3_native_hessian_symmetric)
    (h4 : T_5_3_native_clocked_hessian_analytic)
    (h5 : T_5_3_native_clocked_optical_fundamental)
    (h6 : T_6_3_clocked_optical_fundamental_jets)
    (h7 : T_6_3_native_hessian_along_rays) :
    T_6_3_tp4_native_optical_agreement_of_rays := by
  unfold T_6_3_tp4_native_optical_agreement_of_rays
  intro P DF DB N YF YB physF physB SF SB gF gB i z₀ inF inB hGJ hRay
  exact @tp4_nativeOpticalAgreement_of_rays (fun _ _ _ _ => h1) h2 h3 h4 h5 h6 h7 P DF DB N YF YB physF physB SF SB gF gB i z₀ inF inB hGJ hRay

end ProjectiveTwistorEinsteinGerms.Cards
