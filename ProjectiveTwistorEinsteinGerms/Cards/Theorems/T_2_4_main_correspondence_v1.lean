module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar2_ordinary_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar3_arrows_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4a_chiral_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4b_family_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4c_reality_defs_v1

/-!
# Theorem 2.4 Unified Main Correspondence (`T_2_4_main_correspondence_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) assembling the complete single-`P`
Theorem 2.4 of Paper v1.1 (the v1.1 manuscript, L223–246 and
§8.5 L1700–1711): ONE single fixed admissible presentation `P : GenerationPresentation`
(`IsP59RepairPresentation P`) simultaneously carries all four pillars across arbitrary
numerical `Λ : ℂ` (including `Λ = 0`) and arbitrary algebraic Weyl (Petrov) type:

- **Pillar 1 (§§3–6, L225–232)**: `HasSinglePRoundTrip P` (family-uniform §5/§6 generator
  `𝒢`, six-component prolongation & Cauchy tail, Proposition 5.9 finite-prefix determination
  `R(N, d)`, `ℰ ∘ 𝒢 = 1`, marked Einstein germ recovery, and `𝒢 ∘ ℰ ≃ 1` on all independent
  `S ∈ 𝔖_Λ`);
- **Pillar 2 (§7, App E, §8.1, L227–243)**: `HasRayRecordClassification`,
  `HasProp81ContactAffineComparisons`, `HasProp73OrdinaryRegistration`, and
  `HasThm74OrdinaryCounitsAndCrossInverses P` (`d_rec ∘ Γ = 1`, `Γ ∘ d_rec ≃ 1`, and mutual
  cross-inverses `𝒢 ∘ d_rec`, `Γ ∘ ℰ` on that same `P`);
- **Pillar 3 (§8.3, Def 2.3 `j_B`, L242–243)**: `HasThm83RayAffinePhysicalHom` and
  `HasThm83OrdinaryPhysicalArrowsAndCalibration P` (6D scale-plane Gram determinant `-1`,
  4-layer physical spin-isometry Hom bijections retaining full `SL_2 × SL_2`, source-dependent
  groupoid composition/inverse/associativity, and moving calibration `j_B`);
- **Pillar 4 (Def 2.1, §8.2, §8.4, L244–245)**: `HasThm82ChiralLimitsCore`,
  `HasThm82CurvedChiralCotangentAtlas`, `HasSinglePChiralAxisFamilyAlignment P`,
  `HasSinglePConditionedDiagramCommonDomain P`, `HasSinglePLorentzRealFamilyCommonDomain P`,
  `HasProp84RealSpinArrows`, `HasProp84RayAffineReality`, and
  `HasProp84OrdinaryCoupledReality P`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Unified single-`P` main Theorem 2.4 of Paper v1.1 (`L223–246`, `§8.5 L1700–1711`). -/
def T_2_4_main_correspondence_v1 : Prop :=
  ∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    -- Pillar 1 (§§3–6, L225–232)
    HasSinglePRoundTrip P ∧
    -- Pillar 2 (§7, App E, §8.1, L227–243)
    HasRayRecordClassification ∧
    HasProp81ContactAffineComparisons ∧
    HasProp73OrdinaryRegistration ∧
    HasThm74OrdinaryCounitsAndCrossInverses P ∧
    -- Pillar 3 (§8.3, Def 2.3 j_B, L242–243)
    HasThm83RayAffinePhysicalHom ∧
    HasThm83OrdinaryPhysicalArrowsAndCalibration P ∧
    -- Pillar 4 (Def 2.1, §8.2, §8.4, L244–245)
    HasThm82ChiralLimitsCore ∧
    HasThm82CurvedChiralCotangentAtlas ∧
    HasSinglePChiralAxisFamilyAlignment P ∧
    HasSinglePConditionedDiagramCommonDomain P ∧
    HasSinglePLorentzRealFamilyCommonDomain P ∧
    HasProp84RealSpinArrows ∧
    HasProp84RayAffineReality ∧
    HasProp84OrdinaryCoupledReality P

end ProjectiveTwistorEinsteinGerms.Cards

end
