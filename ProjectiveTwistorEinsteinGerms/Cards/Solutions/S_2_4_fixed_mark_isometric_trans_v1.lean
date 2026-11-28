module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_trans
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_2_4_fixed_mark_isometric_trans_v1 : T_2_4_fixed_mark_isometric_trans := by
  unfold T_2_4_fixed_mark_isometric_trans
  refine ⟨?_, ?_⟩
  · intro g h k hgh hhk
    obtain ⟨F, hF, hF0, hFD, hFe⟩ := hgh
    obtain ⟨G, hG, hG0, hGD, hGe⟩ := hhk
    have hG' : AnalyticAt ℂ G (F 0) := by
      rw [hF0]
      exact hG
    have hGD' : HasFDerivAt G (ContinuousLinearMap.id ℂ Point) (F 0) := by
      rw [hF0]
      exact hGD
    have hc := hGD'.comp (0 : Point) hFD
    rw [ContinuousLinearMap.id_comp] at hc
    refine ⟨fun y => G (F y), hG'.comp hF, ?_, hc, ?_⟩
    · show G (F 0) = 0
      rw [hF0, hG0]
    · have h1 := OriginalAnalyticFormalRealization.pullback_comp_germ F G k hF hF0 hG
      have h2 := OriginalAnalyticFormalRealization.pullback_congr_germ F
        (ActualNonlinearMetricPullback.pullback G k) h hF hF0 hGe
      exact h1.trans (h2.trans hFe)
  · intro g h hgh
    refine ⟨id, analyticAt_id, rfl, hasFDerivAt_id (0 : Point), ?_⟩
    exact (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id id h
      (Eventually.of_forall (fun _ => rfl))).trans hgh.symm

end ProjectiveTwistorEinsteinGerms.Cards
