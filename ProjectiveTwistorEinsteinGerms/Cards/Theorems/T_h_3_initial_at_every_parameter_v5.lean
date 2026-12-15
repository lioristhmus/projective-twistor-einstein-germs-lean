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

/-- At each point of the original parameter space start only with the
prescribed simple on the marked sky, calibrated incidence and prescribed root
data. There is no family of actions on the new skies among the inputs.
The same algebroid, marked module, and calibrated affine lift give the
origin data throughout the open set and a single relative system of
homogeneous coordinates on a compact neighbourhood. -/
def T_h_3_initial_at_every_parameter_v5 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    HasH3RelativeGeometryV4 s Q →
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
