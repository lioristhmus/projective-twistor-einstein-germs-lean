module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open TopologicalSpace

/-- The bounded holomorphic cochains on any system of opens on the fixed
quadric are a Banach space. Evaluation is jointly complex differentiable in
the cochain and the two angular coordinates on each of its open domains. -/
def T_h_3_sky_sup_complete_v5 : Prop :=
  ∀ (I : Type) (U : I → Opens SkySpinPoint) (d : ℕ),
    CompleteSpace (H3SkySup U d) ∧
    ∀ (i : I) (a b : Bool) (u : H3SkySup U d) (z : ℂ × ℂ), skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ
        (fun p : H3SkySup U d × (ℂ × ℂ) => H3SkySup.ev U d i (skySpinChart a b p.2) p.1)
        (u,z)

end ProjectiveTwistorEinsteinGerms.Cards
