module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_physical_naturality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

/-- The actual incidence lift of a calibrated comparison transports the
clock-normalized vertical vector. The moving statement uses the target
calibration on its actual neighborhood of the image mark. -/
def T_h_5_vertical_physical_naturality_v1 : Prop :=
  (∀ {ι κ : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
      (gS gT : MetricField) (h : CalibratedAffineHom ι κ),
    IsCalibratedAffineObject Λ C → IsCalibratedAffineObject Λ D →
    CalibratedAffineRecovers C gS → CalibratedAffineRecovers D gT →
    IsCalibratedAffineComparison C D h →
    HasH5VerticalPhysicalNaturality C D gS gT h) ∧
  (∀ {ι κ : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
      (gS gT : MetricField) (h : CalibratedAffineHom ι κ)
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
      (A : FullSpinGroup.Spin),
    IsCalibratedAffineObject Λ C → CalibratedAffineRecovers C gS →
    h5CalibratedTargetAt D gT (h.base 0) →
    IsCalibratedAffinePhysicalArrow C D rho E phi psi h A →
    HasH5VerticalPhysicalNaturality C D gS gT h)

end ProjectiveTwistorEinsteinGerms.Cards
end
