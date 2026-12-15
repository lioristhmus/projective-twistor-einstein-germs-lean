module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open TopologicalSpace

/-- The central sky's normal-sheaf vanishing supplies holomorphic correction
sections on the original cover. The input and output are the visible tangent
quotient classes of the same central seed, with the sign for subtracting the
correction from the original graph. -/
def T_d_7_raw_central_normal_visible_coboundary_v1 : Prop :=
  ∀ (ι : Type) (seed : RawCentralContactSeed ι) (I : Type)
    (U : I → Opens SkySpinPoint) (_ : ∀ x, ∃ i, x ∈ U i),
    let G := ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
    ∀ C : I → I → G,
      (∀ i j, IsSkyNormalOn seed.O seed.phi seed.sky (skyOpenPatchOfOpen (U i ⊓ U j)) (C i j)) →
      (∀ i j k a b z A, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
        skySpinChart a b z ∈ U k → AtlasInChart seed.O (seed.sky a b z) A →
          C i j a b z A + C j k a b z A = C i k a b z A) →
      ∃ B : I → G,
        (∀ i, IsSkyNormalOn seed.O seed.phi seed.sky (skyOpenPatchOfOpen (U i)) (B i)) ∧
        ∀ i j a b z A, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
          AtlasInChart seed.O (seed.sky a b z) A →
            C i j a b z A = B i a b z A - B j a b z A

end ProjectiveTwistorEinsteinGerms.Cards
