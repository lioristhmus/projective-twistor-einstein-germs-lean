module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped BigOperators

/-- The actual inverse phase of the selected straightening. Its physical image
window is specified together with both inverse laws. -/
structure H1ChosenStraighteningPhaseInverseV1
    (V : Set H3ModQ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt) where
  U : Set F1PhasePt
  inv : F1PhasePt → F1PhasePt
  open_U : IsOpen U
  conic_U : f1IsConic U
  analytic : AnalyticOnNhd ℂ inv U
  into_U : Set.MapsTo phase (h3Tube V rZ rTheta) U
  into_tube : Set.MapsTo inv U (h3Tube V rZ rTheta)
  left_inv : ∀ p ∈ h3Tube V rZ rTheta, inv (phase p) = p
  right_inv : ∀ z ∈ U, phase (inv z) = z
  homogeneous : ∀ z ∈ U, ∀ c : ℂ, c ≠ 0 →
    inv (z.1, c • z.2) = ((inv z).1, c • (inv z).2)

def h1ChosenStraighteningAxisV1 (q : H3ModQ) (t : ℂ) : F1PhasePt :=
  (![0, q 0, q 1], ![t, 0, 0])

def h1ChosenStraighteningLiouvilleV1 (phase : F1PhasePt → F1PhasePt)
    (U : Set F1PhasePt) : Prop :=
  ∀ p ∈ U, ∀ v : F1PhasePt,
    ∑ a : Fin 3, (phase p).2 a * (fderiv ℂ phase p v).1 a = ∑ a : Fin 3, p.2 a * v.1 a

end ProjectiveTwistorEinsteinGerms.Cards

end
