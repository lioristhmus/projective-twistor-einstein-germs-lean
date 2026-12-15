module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology TopologicalSpace

/-- H.3, L4663–4665. Glue a family of compatible chart solutions on the fixed
quadric to an atlas-valued family. The central representatives are the original
ones. Every local formula persists as a joint germ, and contact evaluations of
the parameter derivatives can be read directly in the prescribed chart. -/
def T_h_3_support_gluing_v4 : Prop :=
  ∀ {ι I : Type} (seed : RawCentralContactSeed ι) (W : I → Opens SkySpinPoint)
    (A : I → ι) (q : MPt → I → SkySpinPoint → Fin 5 → ℂ),
    (∀ x, ∃ i, x ∈ W i) →
    (∀ i a b z, skySpinChart a b z ∈ W i →
      AtlasInChart seed.O (seed.sky a b z) (A i) ∧
      q 0 i (skySpinChart a b z) = atlasCoord seed.phi (seed.sky a b z) (A i)) →
    (∀ᶠ t in 𝓝 (0 : MPt),
      (∀ i a b z, skySpinChart a b z ∈ W i →
        DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => q p.1 i (skySpinChart a b p.2)) (t,z)) ∧
      ∀ i j x, x ∈ W i → x ∈ W j →
        q t i x ∈ seed.O (A i) (A j) ∧ seed.phi (A i) (A j) (q t i x) = q t j x) →
    ∃ Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
      Q 0 = seed.sky ∧
      (∃ V ∈ 𝓝 (0 : MPt), ∀ a b,
        IsAtlasHolOn seed.O seed.phi (V ×ˢ Set.univ) (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2)) ∧
      (∀ᶠ t in 𝓝 (0 : MPt), IsSkyChartCompatible seed.O seed.phi (Q t)) ∧
      (∀ᶠ t in 𝓝 (0 : MPt), ∀ i a b z, skySpinChart a b z ∈ W i →
        AtlasInChart seed.O (Q t a b z) (A i) ∧
        atlasCoord seed.phi (Q t a b z) (A i) = q t i (skySpinChart a b z)) ∧
      ∀ i a b z, skySpinChart a b z ∈ W i →
        (∀ᶠ p in 𝓝 ((0 : MPt),z), AtlasInChart seed.O (Q p.1 a b p.2) (A i) ∧
          atlasCoord seed.phi (Q p.1 a b p.2) (A i) = q p.1 i (skySpinChart a b p.2)) ∧
        ∀ v, skyKod seed.phi seed.alpha Q 0 v a b z (A i) =
          seed.alpha (A i) (q 0 i (skySpinChart a b z))
            (fderiv ℂ (fun t => q t i (skySpinChart a b z)) 0 v)

end ProjectiveTwistorEinsteinGerms.Cards
