module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Equality of homogeneous covector representatives up to a unit rescaling. The rows
used in D.9 are unimodular, including the transported rows since the determinant is a unit. -/
def p57SameRay {R : Type} [CommRing R] (v w : Fin 2 → R) : Prop :=
  ∃ u : Rˣ, v = (u : R) • w

/-- The dual action of the original frame change, expressed on the finite affine chart. -/
def p57ProjectiveChart {R : Type} [CommRing R] (T : P57Matrix R) (t s : R) : Prop :=
  p57SameRay (Matrix.vecMul ![1, t] T⁻¹) ![1, s]

/-- Preservation of the distinguished point at infinity in the dual projective line. -/
def p57PreservesInfinity {R : Type} [CommRing R] (T : P57Matrix R) : Prop :=
  p57SameRay (Matrix.vecMul ![0, 1] T⁻¹) ![0, 1]

/-- The whole affine coordinate law with prescribed slope and one common translation. -/
def p57HasCalibratedSlope {R : Type} [CommRing R] (T : P57Matrix R) (c : Rˣ) : Prop :=
  ∃ a : R, ∀ t : R, p57ProjectiveChart T t ((↑c⁻¹ : R) * t + a)

end ProjectiveTwistorEinsteinGerms.Cards
