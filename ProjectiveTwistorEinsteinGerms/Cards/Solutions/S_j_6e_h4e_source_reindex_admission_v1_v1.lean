module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4eSourceMarkJet {Λ : ℂ} {g hN : MetricField} {rho : ℝ}
    {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (hNorm : IsCanonicalNormalChartOf Λ g hN rho E phi psi) {F : Point → Point} (h0 : F 0 = 0) :
    (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi (psi (F 0)) *
      E (psi (F 0))) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  have hPsi : psi 0 = 0 := hNorm.2.2.2.2.2.2.1
  have hDphi : HasFDerivAt phi (ContinuousLinearMap.id ℂ Point) 0 := hNorm.2.2.2.2.1
  have hE : E 0 = 1 := hNorm.2.1.1
  have hJac : ActualNonlinearMetricPullback.jacobian phi 0 = 1 := by
    ext i j
    simp [ActualNonlinearMetricPullback.jacobian, hDphi.fderiv, Matrix.one_apply, Pi.single_apply]
  rw [h0, hPsi, hJac, hE, FullSpinGroup.vectorMatrix_one, mul_one, mul_one]
  ext x i
  simp

theorem S_j_6e_h4e_source_reindex_admission_v1_v1
    (hCore : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (hNear : T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1) :
    T_j_6e_h4e_source_reindex_admission_v1 := by
  constructor
  · intro Λ ι κ C P g hN rho E phi psi h hNorm h0 hPhys
    rcases hPhys with ⟨hAn, _, _, hJet, hSrc, hTgt, hMap, hInv, hLeft, hRight,
      hU, hContact, hCocycle, hSky⟩
    rw [h4eSourceMarkJet hNorm h0] at hJet
    refine ⟨hAn, h0, hJet,
      hSrc, ?_, hMap, hInv, hLeft, hRight, hU, hContact, hCocycle, hSky⟩
    simpa only [h0] using hTgt
  · intro Λ ι _ O F hO hFan hF0 hFD
    obtain ⟨g, hN, rho, E, phi, psi, _, _, hAdm⟩ := (hCore.1 O hO).1
    have hNorm := hAdm.1
    have hPsi : psi 0 = 0 := hNorm.2.2.2.2.2.2.1
    have hPhi : phi 0 = 0 := hNorm.2.2.2.1
    have hRho : 0 < rho := hNorm.1.1
    have hBall : psi (F 0) ∈ Metric.ball (0 : Point) rho := by
      rw [hF0, hPsi]
      exact Metric.mem_ball_self hRho
    have hBack : phi (psi (F 0)) = F 0 := by rw [hF0, hPsi, hPhi]
    have hJet : HasFDerivAt F
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi (psi (F 0)) *
          E (psi (F 0))) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
      rw [h4eSourceMarkJet hNorm hF0]
      exact hFD
    obtain ⟨W, _, hW0, _, hAdmit, _⟩ := hNear.1 O hO
    exact hAdmit F hFan (by rw [hF0]; exact hW0) (hAdm.2 F 1 hFan hBall hBack hJet).1

end ProjectiveTwistorEinsteinGerms.Cards

end
