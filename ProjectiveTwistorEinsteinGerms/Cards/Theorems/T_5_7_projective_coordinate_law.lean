module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_projective_calibration

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Appendix D.9, 3519–3522. The dual action on arbitrary homogeneous rows gives
the fractional law on the unit-denominator chart. Fixing infinity gives the actual
slope, and matching the calibrated affine law forces the square condition. -/
def T_5_7_projective_coordinate_law : Prop :=
  ∀ (R : Type) [CommRing R] (T : P57Matrix R) (c : Rˣ), T.det = (c : R) →
    (∀ x y : R, Matrix.vecMul ![x, y] T⁻¹ =
      ![(↑c⁻¹ : R) * (T 1 1 * x - T 1 0 * y), (↑c⁻¹ : R) * (T 0 0 * y - T 0 1 * x)]) ∧
    (∀ (t s : R) (d : Rˣ), (d : R) = T 1 1 - T 1 0 * t →
      (p57ProjectiveChart T t s ↔ s = (↑d⁻¹ : R) * (T 0 0 * t - T 0 1))) ∧
    (p57PreservesInfinity T ↔ T 1 0 = 0) ∧
    (p57PreservesInfinity T → ∀ t s : R, p57ProjectiveChart T t s ↔
      s = (T 0 0 ^ 2 * (↑c⁻¹ : R)) * t - T 0 0 * T 0 1 * (↑c⁻¹ : R)) ∧
    (p57PreservesInfinity T → p57HasCalibratedSlope T c → T 0 0 ^ 2 = 1)

end ProjectiveTwistorEinsteinGerms.Cards
