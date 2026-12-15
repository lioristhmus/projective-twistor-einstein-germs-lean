module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The part of the given parameter parent where its given marked vector
can normalize the cone local system. -/
def h4ConeFrameParentV1 {B : Type} (P : Set B) (e : B → ℂ) : Set B :=
  {s ∈ P | e s ≠ 0}

/-- A flat presentation of the original relative cone local system,
normalized at the specified reference slit by the actual vector. -/
def h4HasNormalizedConeFlatV1 {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (S : Set B) (g : B → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (e : B → ℂ) (f : B → F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  g4IsRelConeLocalSystemIso S g g4TrivialRelConeLocalSystem f ∧
  ∀ s ∈ S, f s ((false,false),false) f1CalibratedConePt = e s

/-- Compare the same two normalized presentations at the actual endpoints
of a given base map. -/
def h4ConeRatioAlongV1 {B C : Type}
    (f : B → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (g : C → F1ConeCoverIdx → F1QuadricPt → ℂ) (u : B → C) :
    B → F1ConeCoverIdx → F1QuadricPt → ℂ :=
  fun s I z => g (u s) I z / f s I z

end ProjectiveTwistorEinsteinGerms.Cards

end
