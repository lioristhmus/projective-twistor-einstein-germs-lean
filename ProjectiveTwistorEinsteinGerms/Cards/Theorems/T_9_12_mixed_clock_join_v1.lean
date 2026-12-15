module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_affine_shift_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

/-- J.6, at amplitude one. A joint analytic reading of the selected
generated clock exists near each central direction over the open parameter
domain. At every central direction of this product neighborhood it recovers,
as a germ for fixed parameter, the actual clock of any compatible restriction
in every available old chart. The original chart need only belong to the
larger ray atlas. -/
def T_9_12_mixed_clock_join_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k} {Tb Tin : ℝ},
    IsGenerationInput a → IsGenerationPresentation P → IsProp61AnalyticWitness P a Tb Tin W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ p₀ ∈ B.nearby, ∀ (I : K5Chart) (z₀ : P9Pt), CompactModelSky z₀ →
    ∃ (L : Set (GenerationParam k)) (V : Set P9Pt) (t : GenerationParam k × P9Pt → ℂ),
      IsOpen L ∧ p₀ ∈ L ∧ L ⊆ B.nearby ∧ IsOpen V ∧ z₀ ∈ V ∧
      AnalyticOnNhd ℂ t (L ×ˢ V) ∧
      ∀ p ∈ L,
        let S := B.ray p 1
        let Y := B.Y p 1
        ∀ C : CalibratedAffineTuple K5Chart, IsCalibratedAffineObject (a.label p) C →
          HasH5StoredSkyRestriction C S → (∀ i j, C.O i j ⊆ S.2.1 i j) →
          (∀ i j, ∀ z ∈ C.O i j, C.phi i j z = storedPoint Y i j z ∧
            C.c i j z = Y (.multiplier i j false) z) →
          (∀ i j, ∀ z ∈ C.O i j, C.a i j z = h1StoredAffineShiftV1 Y i j z) →
          ∀ z₁ ∈ V, CompactModelSky z₁ →
          ∀ᶠ z in 𝓝 z₁,
            let X := launchRayStart P Y I z
            let w := storedMoser Y I false z
            let q := (-w 3,-w 4)
            let Q := C.Q X I.2 I.1 q
            ∀ l, AtlasInChart C.O Q l →
              z ∈ S.2.1 I l ∧ atlasCoord C.phi Q l = storedPoint Y I l z ∧
              C.tau X I.2 I.1 q l =
                (Y (.multiplier I l false) z)⁻¹ * t (p,z) + h1StoredAffineShiftV1 Y I l z

end ProjectiveTwistorEinsteinGerms.Cards
end
