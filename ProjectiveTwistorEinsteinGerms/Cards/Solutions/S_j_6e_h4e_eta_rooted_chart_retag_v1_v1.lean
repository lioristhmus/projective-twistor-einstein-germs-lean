module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_eta_rooted_chart_retag_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

theorem S_j_6e_h4e_eta_rooted_chart_retag_v1_v1 :
    T_j_6e_h4e_eta_rooted_chart_retag_v1 := by
  intro Λ ι κ α β _ _ O₁ O₂ g hN ρ E φ ψ c rs rt Cs Ct hNorm hρ h0 hc
  have hψ0 : ψ 0 = 0 := hNorm.2.2.2.2.2.2.1
  have hφ0 : φ 0 = 0 := hNorm.2.2.2.1
  have hDφ0 : HasFDerivAt φ (ContinuousLinearMap.id ℂ Point) 0 := hNorm.2.2.2.2.1
  have hE0 : E 0 = 1 := hNorm.2.1.1
  have hJac0 : ActualNonlinearMetricPullback.jacobian φ 0 = 1 := by
    ext i j
    simp [ActualNonlinearMetricPullback.jacobian, hDφ0.fderiv, Matrix.one_apply, Pi.single_apply]
  have hDId0 : HasFDerivAt (id : Point → Point) (ContinuousLinearMap.id ℂ Point) 0 :=
    hasFDerivAt_id 0
  have hJacId0 : ActualNonlinearMetricPullback.jacobian (id : Point → Point) 0 = 1 := by
    ext i j
    simp [ActualNonlinearMetricPullback.jacobian, hDId0.fderiv, Matrix.one_apply, Pi.single_apply]
  obtain ⟨hAn, -, -, hJetOld, hTail⟩ := hc.1
  have hJet : HasFDerivAt c.affHom.base
      (Matrix.toLin' (FullSpinGroup.vectorMatrix c.spin)).toContinuousLinearMap 0 := by
    simpa only [id_eq, h0, hJacId0, one_mul] using hJetOld
  refine ⟨⟨hAn, ?_, ?_, ?_, hTail⟩, hc.2⟩
  · rw [h0, hψ0]
    exact Metric.mem_ball_self hρ
  · rw [h0, hψ0, hφ0]
  · simpa only [h0, hψ0, hJac0, hE0, one_mul] using hJet

end ProjectiveTwistorEinsteinGerms.Cards

end
