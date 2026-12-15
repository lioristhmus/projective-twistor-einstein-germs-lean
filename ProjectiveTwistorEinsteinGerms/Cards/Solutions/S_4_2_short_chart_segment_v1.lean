module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_chart_segment
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_uniform_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_free_parent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_invariance
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_step
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp Set
open scoped Matrix

theorem S_4_2_short_chart_segment_v1 (graphs : T_4_2_short_uniform_graph)
    (parent : T_4_2_short_free_parent) (est : T_4_2_hit_estimates)
    (spin : T_4_2_null_readout) (inv : T_4_2_short_plaque_invariance)
    (step : T_4_2_short_plaque_step) : T_4_2_short_chart_segment := by
  intro g F γ ρ₀ R K T hf
  obtain ⟨δ,C,hδ,hR,_,_,hall⟩ := graphs g F γ ρ₀ R K T hf
  refine ⟨δ,hδ,hR,?_⟩
  intro c w hw
  let x := hitBase c w
  let k := canonDir F c w
  let p := (p1Hat c.1,p1Hat c.2)
  let f := γ x k
  obtain ⟨θ,_,hd,hi,_,hsub⟩ := hall c w hw
  have hx : ‖x‖ < R := hw.1.trans_le hR
  have hwR : w ∈ canonChart R c := ⟨hx,hw.2⟩
  obtain ⟨_,hnear,hk⟩ := (est g F γ ρ₀ R K T hf).1 c w hx hw.2.1 hw.2.2
  have hp : 1/50 < ‖k p‖ := by
    have h := norm_sub_le (k p) (k p-1)
    rw [sub_sub_cancel,norm_one] at h
    change ‖k p-1‖ ≤ _ at hnear
    linarith
  have hnull : metricPair (g x) k k = 0 := by
    let v := nullDir c (hitDir w)
    have he : metricPair (((F x)ᵀ * g x) * F x) v v = metricPair (g x) k k := by
      unfold metricPair
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      rfl
    rw [← he, (hf.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr hx)).2.1]
    exact spin.1 c (hitDir w)
  obtain ⟨θ₀,_,_,hparent⟩ := parent g F γ ρ₀ R K T hf c w hwR
  have hT : 0 < T := by linarith [hf.1,hf.2.1]
  have htime (u : ℂ) (hu : u ∈ ball 0 δ) : ‖θ u‖ ≤ 4*‖u‖ ∧ f (θ u) p = u := by
    obtain ⟨ht,hproj⟩ := hi u hu
    refine ⟨?_,hproj⟩
    by_cases small : ‖u‖ < T/8
    · obtain ⟨hb,_,_,huniq⟩ := hparent u (mem_ball_zero_iff.mpr small)
      rw [huniq (θ u) (by linarith) hproj]
      exact hb
    · linarith [le_of_not_gt small]
  refine ⟨θ,hd,hi,?_⟩
  intro r hr hrδ hrT P hP Q rel
  have hQ := (inv g F γ ρ₀ R K T hf x k p hx hk hp δ r θ (by linarith) (by linarith)
    hi P Q rel).mp hP
  exact step g F γ ρ₀ R K T hf x k p hx hk hp hnull
    δ r θ hrT hd.continuousOn htime (hsub r hr).1.isPreconnected P Q hP hQ
end ProjectiveTwistorEinsteinGerms.Cards
