module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open TopologicalSpace

/-- Linear exactness for deformations of the map from the fixed quadric.
Every Čech one-cocycle with coefficients in the ambient tangent bundle
along the single central embedding splits on the original open cover.
At a point in a pairwise overlap both sections are read in the same
ambient chart. The sign matches the residual of map gluing in H.3.
When the overlap derivatives and cocycle are uniformly bounded in
fixed visible charts, the same primitive is bounded in those charts. -/
def T_h_3_raw_ambient_coboundary_v4 : Prop :=
  ∀ (ι : Type) (seed : RawCentralContactSeed ι) (I : Type)
    (U : I → Opens SkySpinPoint) (_ : ∀ x, ∃ i, x ∈ U i),
    let E := Bool → Bool → ℂ × ℂ → ι → Fin 5 → ℂ
    ∀ C : I → I → E,
      (∀ i j, IsSkyAmbientTangentOn (skyOpenPatchOfOpen (U i ⊓ U j))
        seed.O seed.phi seed.sky (C i j)) →
      (∀ i j k a b z A, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
        skySpinChart a b z ∈ U k → AtlasInChart seed.O (seed.sky a b z) A →
          C i j a b z A + C j k a b z A = C i k a b z A) →
      ∃ B : I → E,
        (∀ i, IsSkyAmbientTangentOn (skyOpenPatchOfOpen (U i)) seed.O seed.phi seed.sky (B i)) ∧
        (∀ i j a b z A, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
          AtlasInChart seed.O (seed.sky a b z) A →
            C i j a b z A = B i a b z A - B j a b z A) ∧
        ∀ (A : I → ι) (M : ℝ), 0 ≤ M →
          (∀ i a b z, skySpinChart a b z ∈ U i → AtlasInChart seed.O (seed.sky a b z) (A i)) →
          (∀ i j a b z, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
            ‖C i j a b z (A i)‖ ≤ M ∧
            ‖fderiv ℂ (seed.phi (A j) (A i)) (atlasCoord seed.phi (seed.sky a b z) (A j))‖ ≤ M) →
          ∃ R : ℝ, ∀ i a b z, skySpinChart a b z ∈ U i → ‖B i a b z (A i)‖ ≤ R

end ProjectiveTwistorEinsteinGerms.Cards
