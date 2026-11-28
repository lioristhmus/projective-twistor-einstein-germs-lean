module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_tractor_transport_cocycle_v1.convex_aff (τ a : ℂ) (T : ℝ) :
    Convex ℝ {s : ℂ | ‖τ + a * s‖ < T} := by
  intro p hp q hq α β hα hβ hαβ
  have hp' : τ + a * p ∈ Metric.ball (0 : ℂ) T := mem_ball_zero_iff.mpr hp
  have hq' : τ + a * q ∈ Metric.ball (0 : ℂ) T := mem_ball_zero_iff.mpr hq
  have h := convex_ball (0 : ℂ) T hp' hq' hα hβ hαβ
  have e : α • (τ + a * p) + β • (τ + a * q) = τ + a * (α • p + β • q) := by
    have h1 : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
    simp only [Complex.real_smul]
    linear_combination τ * h1
  rw [e] at h
  exact mem_ball_zero_iff.mp h

theorem S_4_2_tractor_transport_cocycle_v1 (hL : T_4_2_tractor_linear)
    (hPar : T_4_2_tractor_transport_parallel) (hFR : T_4_2_flow_reparam) :
    T_4_2_tractor_transport_cocycle := by
  unfold T_4_2_tractor_transport_cocycle
  intro Λ g γ P ρ₀ R K T hball hflow hP hρ x k τ a hx hk hτ hy hk' t ht hτt
  obtain ⟨-, -, -, hconn, -⟩ := hL
  have hPar' := hPar
  unfold T_4_2_tractor_transport_parallel at hPar'
  have hFR' := hFR
  unfold T_4_2_flow_reparam at hFR'
  have hg2 : ∀ y : Point, ‖y‖ < ρ₀ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0 :=
    fun y hy => ⟨(hball y hy).1, (hball y hy).2.2⟩
  obtain ⟨-, hfield⟩ :=
    hPar' Λ g γ P ρ₀ R K T hball hflow hP hρ (γ x k τ) (a • deriv (γ x k) τ) hy hk'
  have hT0 : 0 < T := lt_of_le_of_lt (norm_nonneg t) ht
  have hDo : IsOpen (Metric.ball (0 : ℂ) T ∩ {s : ℂ | ‖τ + a * s‖ < T}) :=
    Metric.isOpen_ball.inter (isOpen_lt
      (continuous_const.add (continuous_const.mul continuous_id)).norm continuous_const)
  have hDc : Convex ℝ (Metric.ball (0 : ℂ) T ∩ {s : ℂ | ‖τ + a * s‖ < T}) :=
    (convex_ball 0 T).inter (S_4_2_tractor_transport_cocycle_v1.convex_aff τ a T)
  have hD0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) T ∩ {s : ℂ | ‖τ + a * s‖ < T} := by
    refine ⟨Metric.mem_ball_self hT0, ?_⟩
    show ‖τ + a * 0‖ < T
    rw [mul_zero, add_zero]
    exact hτ
  have hPgeo := hP.2 x k hx hk
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec]
  have h := hfield (Metric.ball (0 : ℂ) T ∩ {s : ℂ | ‖τ + a * s‖ < T})
    (fun s => (P x k (τ + a * s)).mulVec v) hDo hDc hD0
    (fun s hs => mem_ball_zero_iff.mp hs.1) ?_ t ⟨mem_ball_zero_iff.mpr ht, hτt⟩
  · simp only [mul_zero, add_zero] at h
    exact h
  · intro s hs
    have hs1 : ‖s‖ < T := mem_ball_zero_iff.mp hs.1
    have hs2 : ‖τ + a * s‖ < T := hs.2
    obtain ⟨hR1, hR2⟩ := hFR' g γ ρ₀ R K T hg2 hflow hρ x k τ a hx hk hτ hy hk' s hs1 hs2
    have hPd := hPgeo.2 (τ + a * s) hs2 v
    have haff : HasDerivAt (fun r : ℂ => τ + a * r) a s := by
      have h' := ((hasDerivAt_id' s).const_mul a).const_add τ
      rwa [mul_one] at h'
    have hc := hPd.scomp s haff
    refine hc.congr_deriv ?_
    rw [hR1, hR2, (hconn Λ g (γ x k (τ + a * s)) (deriv (γ x k) (τ + a * s)) 0
      ((P x k (τ + a * s)).mulVec v) 0 a).2.2.2]
    exact smul_neg a _

end ProjectiveTwistorEinsteinGerms.Cards
