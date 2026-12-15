module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology TopologicalSpace

/-- H.3, L4663–4679 and D.7, L3404–3408. A chart-compatible holomorphic
deformation with injective central contact Kodaira map yields an actual sky
incidence for the same atlas and contact forms. The hypotheses concern only
the local map germ and the marked member, with no nearby completeness,
embedding, polarization, or Legendrian condition. In the second form, the
initial data are local solutions with four specified first-order contact
readings. The result uses those very solutions in the given charts. -/
def T_h_3_complete_support_persistence_v4 : Prop :=
  (∀ {ι : Type} (seed : RawCentralContactSeed ι)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    Q 0 = seed.sky →
    (∃ V ∈ 𝓝 (0 : MPt), ∀ a b,
      IsAtlasHolOn seed.O seed.phi (V ×ˢ Set.univ) (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2)) →
    (∀ᶠ t in 𝓝 (0 : MPt), IsSkyChartCompatible seed.O seed.phi (Q t)) →
    (∀ v : MPt, (∀ a b z i, AtlasInChart seed.O (seed.sky a b z) i →
      skyKod seed.phi seed.alpha Q 0 v a b z i = 0) → v = 0) →
    IsSkyIncidence seed.U seed.O seed.phi seed.alpha seed.c Q) ∧
  ∀ {ι I : Type} (s : RawCentralContactSeed ι) (U : I → Opens SkySpinPoint)
    (A : I → ι) (q : MPt → I → SkySpinPoint → Fin 5 → ℂ)
    (grid : Fin 4 → ℂ × ℂ) (C : Fin 4 → ι) (e : Fin 4 ≃ FixedTangent.Index),
    (∀ x, ∃ i, x ∈ U i) →
    (∀ i a b z, skySpinChart a b z ∈ U i →
      AtlasInChart s.O (s.sky a b z) (A i) ∧
      q 0 i (skySpinChart a b z) = atlasCoord s.phi (s.sky a b z) (A i)) →
    (∀ᶠ t in 𝓝 (0 : MPt),
      (∀ i a b z, skySpinChart a b z ∈ U i →
        DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => q p.1 i (skySpinChart a b p.2)) (t,z)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j →
        q t i x ∈ s.O (A i) (A j) ∧ s.phi (A i) (A j) (q t i x) = q t j x) →
    (∀ j, AtlasInChart s.O (s.sky false false (grid j)) (C j)) →
    (∀ v : MPt, ∃ w,
      IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky w ∧
      (∀ i a b z, skySpinChart a b z ∈ U i →
        fderiv ℂ (fun t => q t i (skySpinChart a b z)) 0 v = w a b z (A i)) ∧
      ∀ j, s.alpha (C j) (atlasCoord s.phi (s.sky false false (grid j)) (C j))
        (w false false (grid j) (C j)) = v (e j)) →
    ∃ Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
      Q 0 = s.sky ∧ IsSkyIncidence s.U s.O s.phi s.alpha s.c Q ∧
      ∀ᶠ t in 𝓝 (0 : MPt), ∀ i a b z, skySpinChart a b z ∈ U i →
        AtlasInChart s.O (Q t a b z) (A i) ∧
        atlasCoord s.phi (Q t a b z) (A i) = q t i (skySpinChart a b z)

end ProjectiveTwistorEinsteinGerms.Cards
