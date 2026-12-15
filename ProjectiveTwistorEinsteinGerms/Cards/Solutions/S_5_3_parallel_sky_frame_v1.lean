module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_sky_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_initial_sky_null_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_null_frame

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_5_3_parallel_sky_frame_v1 (initial : T_5_3_initial_sky_null_frame)
    (extendFrame : T_5_3_parallel_null_frame) : T_5_3_parallel_sky_frame := by
  intro g F γ ρ R K T hit x c z hx hz hw k
  obtain ⟨_,_,_,_,_,radial,_,hbound,_⟩ := show IsHitFlowData g F γ ρ R K T from hit
  have hxb : x ∈ Metric.ball (0 : Point) R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have gram := (radial.2 x hxb).2.1
  obtain ⟨B,hkB,hdet,hgram⟩ := initial (g x) (F x) gram c z
  have hk : ‖B.col (0,0)‖ < K := by rw [hkB]; exact hbound c x z hx hz hw
  obtain ⟨H,_,hH⟩ := extendFrame g F γ ρ R K T hit x B hx hk hdet hgram
  refine ⟨H,?_⟩
  intro t ht
  have h := hH t ht
  rw [hkB,hgram] at h
  exact h

end ProjectiveTwistorEinsteinGerms.Cards
