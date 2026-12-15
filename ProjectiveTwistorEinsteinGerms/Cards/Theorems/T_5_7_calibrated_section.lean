module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_projective_calibration
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Appendix D.9, 3519–3522 on local complex coefficient algebras (in particular
finite ones). The fixed residue branch lifts without a reducedness hypothesis.
The original moving-argument Cauchy section equation follows from calibration. -/
def T_5_7_calibrated_section : Prop :=
  ∀ (R Zi Zj : Type) [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    (φ : Zj → Zi) (si : Zi → P57State R) (sj : Zj → P57State R)
    (B : Zj → P57Matrix R) (c : Rˣ) (z : Zj),
    let T := p57Adapt φ si sj B z
    (B z).det = (c : R) → p57PreservesInfinity T → p57HasCalibratedSlope T c →
    IsLocalRing.residue R (T 0 0) = 1 →
    IsUnit (T 0 0 + 1) ∧ T 0 0 = 1 ∧ T = p57Triangle (T 0 1) c ∧
    T.mulVec ![1, 0] = ![1, 0] ∧ (B z).mulVec (p57Column (sj z)) = p57Column (si (φ z))

end ProjectiveTwistorEinsteinGerms.Cards
