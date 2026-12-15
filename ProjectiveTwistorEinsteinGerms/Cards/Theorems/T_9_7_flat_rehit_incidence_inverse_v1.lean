module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_readout_defs_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The actual three flat scalar-incidence coordinates, together with the
normal transverse hyperplane coordinate, give a linear chart of the base
point. Its inverse at the prescribed contact point is the flat re-hit. -/
def T_9_7_flat_rehit_incidence_inverse_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
  ∀ (i : K5Chart) (z : P9Pt),
    let q : K5Dir := ![z 2, z 4]
    ∃ L : MPt ≃L[ℂ] (Fin 4 → ℂ),
      (∀ x, let t := k5Jet1 (ft2FlatScalar i x) q
        L x = ![t 0, t 1, t 3, x (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)]) ∧
      L (ft2RayBase i z) = ![z 0, z 1, z 3, (0 : ℂ)]

end ProjectiveTwistorEinsteinGerms.Cards

end
