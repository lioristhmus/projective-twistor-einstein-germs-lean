module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Set Filter
open scoped Topology

/-- The initial at every parameter of H.3 for any prescribed relative incidence.
Only geometric regularity and separation of the four marked images are
used. The ten-dimensional auxiliary normalization is not imposed on the sky. -/
def T_h_3_prescribed_initial_at_every_parameter_v6 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    (
      Q 0 = s.sky ∧
      (∀ᶠ ρ in 𝓝 (0 : B), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
        (s.c ρ) (fun x => Q (ρ,x))) ∧
      (∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧
        IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun x => Q (t.1,x)) t.2 ∧
        (let N := fun (v : MPt) a b (z : ℂ × ℂ) i =>
            (skyTangentRange (s.phi t.1) (Q t) a b z i).mkQ
              (fderiv ℂ (fun y => atlasCoord (s.phi t.1) (Q (t.1,y) a b z) i) t.2 v);
          (∀ v, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) (N v)) ∧
          (∀ n, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) n →
            ∃! v, ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i → n a b z i = N v a b z i) ∧
          ∃ μ, IsSkyLineSection (s.O t.1) (s.phi t.1) (s.c t.1) (Q t) (-1) (-1) μ ∧ SkyNowhereZero (s.O t.1) (Q t) μ ∧
          ∃ L : RawCentralBilinear ≃ₗ[ℂ] MPt,
            (∀ v : RawCentralBilinear, (∀ w, rawCentralPolar v w = 0) → v = 0) ∧
            (∀ v : RawCentralBilinear, v 0 * v 3 = v 1 * v 2 ↔
              ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z) ∧
            ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
              (∀ v, skyKod (s.phi t.1) (s.alpha t.1) (fun x => Q (t.1,x)) t.2 (L v) a b z i = μ a b z i * rawBilinearValue a b v z) ∧
              (∃ R : ((Fin 5 → ℂ) ⧸ skyTangentRange (s.phi t.1) (Q t) a b z i) ≃ₗ[ℂ] (Fin 3 → ℂ),
                ∀ v, R (N (L v) a b z i) = rawBilinearJet a b z v) ∧
              Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
              ∀ v, N (L v) a b z i = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
        ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
          s.HolAt Q a b t z i ∧
          let f := fun p : (B × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
          let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
          let derivFamily := fderiv ℂ (fun p : (B × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
          Function.Surjective d ∧ Function.Surjective derivFamily ∧
          Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
          Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
      let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
      (∀ᶠ t in 𝓝 (0 : (B × MPt) × MPt),
        (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
          (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
    ∀ (Ω : Set B) (L : B → ℂ) (S : B → RawCentralContactSeed ι)
      (A : ∀ b, H3InitialSimpleV4 (S b))
      (τ : B → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
      (c : B → ι → ι → MPt → ℂ) (lift : B → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
      (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
    (∀ b ∈ Ω, (A b).Valid ∧
      (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
      (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
    (∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => (A p.1).u1Shift i j p.2)
      {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
    let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
    let O := fun b => { J b with tau := lift b }
    (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
    (∀ b ∈ Ω, h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central ∧
      OpIsLocallyStandardModuleAtV2 (O b) 0 ∧
      H3OriginAlgebraV4 (L b) (O b) ∧
      (H3RootDataV4 (O b) → IsH3PointAlgebroidV4 (L b) (O b) ∧ HasH3PointTransportV4 (O b))) ∧
    ∃ (K : Set B) (V : Set (B × MPt)) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
      K ∈ 𝓝 0 ∧ IsCompact K ∧ (∀ b ∈ K, (b,(0 : MPt)) ∈ V) ∧
      H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh

end ProjectiveTwistorEinsteinGerms.Cards
end
