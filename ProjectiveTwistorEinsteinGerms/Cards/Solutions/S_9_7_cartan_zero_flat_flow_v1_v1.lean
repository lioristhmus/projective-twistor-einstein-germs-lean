module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_cartan_zero_flat_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_cartan_zero_flat_metric_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology Matrix BigOperators

private theorem cartanZero_const_on_disk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hd : ∀ t ∈ ball (0 : ℂ) r, HasDerivAt f 0 t) : EqOn f (fun _ => f 0) (ball 0 r) :=
  isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t _ => (hasDerivAt_const t (f 0)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv.trans (hasDerivAt_const t (f 0)).deriv.symm)
    (mem_ball_self hr) rfl

private theorem cartanZero_const_on_punctured_disk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {r : ℝ} (hr : 1 < r)
    (hAn : AnalyticOnNhd ℂ f (ball (0 : ℂ) r))
    (hd : ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 → HasDerivAt f 0 t) : f 1 = f 0 := by
  let D := ball (0 : ℂ) r
  let K := ball (1 : ℂ) ((min 1 (r - 1)) / 2)
  have hRad : 0 < min 1 (r - 1) / 2 := half_pos (lt_min zero_lt_one (sub_pos.mpr hr))
  have hK (t : ℂ) (ht : t ∈ K) : t ∈ D ∧ t ≠ 0 := by
    change dist t 1 < min 1 (r - 1) / 2 at ht
    have hdist : dist t 1 < r - 1 := lt_of_lt_of_le ht (by linarith [min_le_right 1 (r - 1)])
    refine ⟨?_, ?_⟩
    · change dist t 0 < r
      calc
        dist t 0 ≤ dist t 1 + dist (1 : ℂ) 0 := dist_triangle _ _ _
        _ < r := by simpa [dist_zero_right] using (show dist t 1 + 1 < r by linarith)
    · intro he
      subst t
      have hbad : (1 : ℝ) < min 1 (r - 1) / 2 := by simpa [dist_comm, dist_zero_right] using ht
      linarith [min_le_left 1 (r - 1)]
  have hOne : (1 : ℂ) ∈ K := mem_ball_self hRad
  have hOn : EqOn f (fun _ => f 1) K :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun t ht => (hd t (hK t ht).1 (hK t ht).2).differentiableAt.differentiableWithinAt)
      (fun t _ => (hasDerivAt_const t (f 1)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (hK t ht).1 (hK t ht).2).deriv.trans (hasDerivAt_const t (f 1)).deriv.symm)
      hOne rfl
  exact (hAn.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := f 1))
    (convex_ball _ _).isPreconnected (hK 1 hOne).1
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hOne) fun t ht => hOn ht)
    (mem_ball_self (zero_lt_one.trans hr))).symm

theorem S_9_7_cartan_zero_flat_flow_v1_v1 (hFlat : T_9_7_cartan_zero_flat_metric_v1) :
    T_9_7_cartan_zero_flat_flow_v1 := by
  intro k P a W hW p hp
  have h0 : (0 : ℂ) ∈ closedBall 0 W.Tb := mem_closedBall_self (zero_lt_one.trans hW.1).le
  have hFlow := (hW.2.2.2.2.2 p hp 0 h0).2.2.2.1
  have hFlatAt := hFlat P a W hW p hp
  let F := W.frame p 0
  let G := W.geodesic p 0
  have hRadial := hFlow.2.2.2.2.2.1
  have hGeodesic := hFlow.2.2.2.2.2.2.1
  constructor
  · intro x hx
    by_cases hX : x = 0
    · rw [hX]; exact hRadial.1
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hX
    let r := W.chartRadius / ‖x‖
    have h1r : 1 < r := (lt_div_iff₀ hpos).mpr (by simpa [mem_ball_zero_iff] using hx)
    have hxAt (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        t • x ∈ ball (0 : Point) W.chartRadius := by
      rw [mem_ball_zero_iff, norm_smul]
      exact (lt_div_iff₀ hpos).mp (mem_ball_zero_iff.mp ht)
    ext u v
    let f := fun t : ℂ => F (t • x) u v
    have hAn : AnalyticOnNhd ℂ f (ball (0 : ℂ) r) := by
      intro t ht
      have hAt := (hRadial.2 (t • x) (hxAt t ht)).1 u v
      exact hAt.comp (f := fun t : ℂ => t • x)
        (((ContinuousLinearMap.id ℂ ℂ).smulRight x).analyticAt t)
    have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) (ht0 : t ≠ 0) : HasDerivAt f 0 t := by
      have hAt := hRadial.2 (t • x) (hxAt t ht)
      have hConn {b c d : Index} : connection (W.metric p 0)
          (ordinaryMetricInverse (W.metric p 0)) (t • x) b c d = 0 :=
        (hFlatAt _ (ball_subset_ball hFlow.2.2.1.le (hxAt t ht))).2 _ _ _
      have hDx := hAt.2.2 u v
      simp [hConn] at hDx
      let L := fderiv ℂ (fun y => F y u v) (t • x)
      have hL : L x = 0 := (mul_eq_zero.mp (show t * L x = 0 by simpa [L] using hDx)).resolve_left ht0
      have hFD := (hAt.1 u v).differentiableAt.hasFDerivAt
      have hd0 := hFD.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
      simp only [one_smul] at hd0
      change HasDerivAt f (L x) t at hd0
      rwa [hL] at hd0
    have hEq : F x u v = F 0 u v := by
      simpa only [f, one_smul, zero_smul] using cartanZero_const_on_punctured_disk h1r hAn hd
    have hF₀ : F 0 = 1 := hRadial.1
    change F x u v = (1 : Matrix Index Index ℂ) u v
    simpa only [hF₀] using hEq
  · intro x vel hx hv t ht
    obtain ⟨hinit, hderiv, hSecond⟩ := hGeodesic.2 x vel hx hv
    have hrad : 0 < W.timeRadius := by linarith [hFlow.1, hFlow.2.1]
    have hD₂ (τ : ℂ) (hτ : τ ∈ ball (0 : ℂ) W.timeRadius) : HasDerivAt (deriv (G x vel)) 0 τ := by
      have hτ' := mem_ball_zero_iff.mp hτ
      have hPos : G x vel τ ∈ ball (0 : Point) W.radius := mem_ball_zero_iff.mpr
        (hFlow.2.2.2.2.2.2.2.2.1 x vel τ hx hv hτ')
      have hConn := (hFlatAt _ hPos).2
      have hAct : christoffelAction (W.metric p 0) (G x vel τ)
          (deriv (G x vel) τ) (deriv (G x vel) τ) = 0 := by
        funext i
        simp [christoffelAction, hConn]
      have hSecond' := hSecond τ hτ'
      change HasDerivAt (deriv (G x vel))
        (-christoffelAction (W.metric p 0) (G x vel τ) (deriv (G x vel) τ) (deriv (G x vel) τ)) τ at hSecond'
      simpa only [hAct, neg_zero] using hSecond'
    have hVel (τ : ℂ) (hτ : τ ∈ ball (0 : ℂ) W.timeRadius) : deriv (G x vel) τ = vel :=
      (cartanZero_const_on_disk hrad hD₂ hτ).trans hderiv
    have hPos (τ : ℂ) (hτ : τ ∈ ball (0 : ℂ) W.timeRadius) :
        HasDerivAt (fun t => G x vel t - t • vel) 0 τ := by
      have hAna := (hFlow.2.2.2.2.2.2.2.2.2.1 (x, vel, τ) ⟨hx, hv, mem_ball_zero_iff.mp hτ⟩).comp
        (f := fun t : ℂ => (x, vel, t)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hPos' := hAna.differentiableAt.hasDerivAt.sub ((hasDerivAt_id τ).smul_const vel)
      simp only [one_smul] at hPos'
      change HasDerivAt (fun t => G x vel t - t • vel) (deriv (G x vel) τ - vel) τ at hPos'
      simpa only [hVel τ hτ, sub_self] using hPos' 
    have hτ : t ∈ ball (0 : ℂ) W.timeRadius := mem_ball_zero_iff.mpr ht
    have hFlowConst := cartanZero_const_on_disk hrad hPos hτ
    have hG₀ : G x vel 0 = x := hinit
    simp only [zero_smul, sub_zero, hG₀] at hFlowConst
    exact ⟨by simpa only [add_comm] using (sub_eq_iff_eq_add.mp hFlowConst), hVel t hτ⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
