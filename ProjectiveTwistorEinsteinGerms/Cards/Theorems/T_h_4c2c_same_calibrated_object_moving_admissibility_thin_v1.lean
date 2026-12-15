module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

def T_h_4c2c_same_calibrated_object_moving_admissibility_thin_v1 : Prop :=
  let calPullbackAdm :=
    fun {ι : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (g hN : MetricField) (ρ : ℝ)
        (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point) =>
      IsCanonicalNormalChartOf Λ g hN ρ E φ ψ ∧
      ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        AnalyticAt ℂ F 0 →
        ψ (F 0) ∈ Metric.ball (0 : Point) ρ →
        φ (ψ (F 0)) = F 0 →
        HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C) ∧
        CalibratedAffineRecovers (calibratedAffineBasePullback F C)
          (ActualNonlinearMetricPullback.pullback F g)
  -- (0) Object-level admissible canonical normal charts (chosen BEFORE any morphisms).
  (∀ {Lam : ℂ} {ι : Type} [Fintype ι] (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Lam O →
      let C := opToCalibratedAffine O
      (∃ (g hN : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
        CalibratedAffineRecovers C g ∧
        (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
        calPullbackAdm Lam C g hN ρ E φ ψ) ∧
      (∀ (g hN : MetricField) (ρ₀ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
        CalibratedAffineRecovers C g →
        IsCanonicalNormalChartOf Lam g hN ρ₀ E φ ψ →
        ∃ ρ > 0, ρ ≤ ρ₀ ∧ calPullbackAdm Lam C g hN ρ E φ ψ))

end ProjectiveTwistorEinsteinGerms.Cards
end
