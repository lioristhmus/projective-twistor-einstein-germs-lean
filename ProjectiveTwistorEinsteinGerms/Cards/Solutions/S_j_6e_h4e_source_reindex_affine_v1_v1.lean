module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_affine_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

theorem S_j_6e_h4e_source_reindex_affine_v1_v1 :
    T_j_6e_h4e_source_reindex_affine_v1 := by
  intro ι κ O P rho E phi psi F h s hFan hF0 hFD hPhys
  rcases hPhys with ⟨hAn, hBall, hChart, hD, hSrc, hTgt, hMap, hInv, hLeft, hRight,
    hUnits, hContact, hCocycle, hSky⟩
  have hFnd : Tendsto F (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hF0] using hFan.continuousAt.tendsto
  have hAnAt : AnalyticAt ℂ h.base (F 0) := by simpa only [hF0] using hAn
  have hDAt : HasFDerivAt h.base
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi (psi (h.base 0)) *
        E (psi (h.base 0))) * FullSpinGroup.vectorMatrix s)).toContinuousLinearMap (F 0) := by
    simpa only [hF0] using hD
  refine ⟨hAnAt.comp hFan, ?_, ?_, ?_, ?_, ?_, hMap, hInv, hLeft, hRight,
    hUnits, hContact, hCocycle, hFnd.eventually hSky⟩
  · change psi (h.base (F 0)) ∈ Metric.ball (0 : Point) rho
    simpa only [hF0] using hBall
  · change phi (psi (h.base (F 0))) = h.base (F 0)
    simpa only [hF0] using hChart
  · change HasFDerivAt (fun x => h.base (F x))
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi (psi (h.base (F 0))) *
          E (psi (h.base (F 0)))) * FullSpinGroup.vectorMatrix s)).toContinuousLinearMap 0
    rw [hF0]
    exact (hDAt.comp (0 : Point) hFD).congr_fderiv (ContinuousLinearMap.comp_id _)
  · simpa only [opToCalibratedAffine, h4ReindexPointV1, Function.comp_apply, hF0] using hSrc
  · simpa only [hF0] using hTgt

end ProjectiveTwistorEinsteinGerms.Cards

end
