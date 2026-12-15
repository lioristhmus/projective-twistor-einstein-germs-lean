module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Set Filter
open scoped Topology

/-- The classifying relative sky of H.3 supplies homogeneous coordinates on
an open neighbourhood of a compact neighbourhood of the marked parameter.
The affine data occupy the very same sky and atlas. The shift is the given
relative torsor coordinate. No off-centre module family is used. -/
def T_h_3_relative_homogeneous_origin_v5 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    HasH3RelativeGeometryV4 s Q →
    ∀ (Ω : Set B) (L : B → ℂ) (O : B → IndependentOperatorTuple ι),
      IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
      (∀ b ∈ Ω, (O b).UY = s.U b ∧ (O b).OY = s.O b ∧ (O b).phiY = s.phi b ∧
        (O b).alphaY = s.alpha b ∧ (O b).cY = s.c b ∧ (O b).Q = fun x => Q (b,x)) →
      (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
      (∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => (O p.1).u1Shift i j p.2)
        {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
      ∃ (K : Set B) (V : Set (B × MPt)) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
        K ∈ 𝓝 0 ∧ IsCompact K ∧ (∀ b ∈ K, (b,(0 : MPt)) ∈ V) ∧
        H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh

end ProjectiveTwistorEinsteinGerms.Cards
end
