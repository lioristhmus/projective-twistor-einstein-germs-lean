module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology

/-- A joint chart parent of the actual independent operator family supplies the
contact coordinates for relative D.7, including the shift read from the same
first negative-degree torsor coefficient. The angle arguments of the homogeneous
support presentation refer to the original family of skies. -/
def T_h_1_relative_torsor_parent_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Set E) (P : Set (E × MPt)) (Λ : E → ℂ)
    (O : E → IndependentOperatorTuple ι) (Qh : H1SkyHomogeneousPtV1 E → ι × P9Pt),
    let C := fun s => opToCalibratedAffine (O s)
    IsOpen P → P ⊆ B ×ˢ univ →
    (∀ s ∈ B, IsIndependentOperatorObjectV2 (Λ s) (O s)) →
    (∀ p ∈ P, IsSkyAt (O p.1).OY (O p.1).phiY (O p.1).alphaY (O p.1).cY (O p.1).Q p.2) →
    (∀ i j, AnalyticOnNhd ℂ (fun p : E × P9Pt => (O p.1).phiY i j p.2)
      (h1RelativeContactOverlapV1 B C i j)) →
    ∀ (L : ι → ι → Set (E × F1PhasePt)),
      (∀ i j, IsOpen (L i j)) →
      (∀ i j, ∀ u ∈ L i j, u.1 ∈ B ∧ u.2 ∈ (O u.1).OOp i j) →
      (∀ i j s, f1IsConic {q | (s,q) ∈ L i j}) →
      (∀ i j, ∀ p ∈ h1RelativeContactOverlapV1 B C i j,
        ∃ t : ℂ, t ≠ 0 ∧ (p.1,f1ContactToPhase p.2 t) ∈ L i j) →
      (∀ i j, AnalyticOnNhd ℂ (fun u : E × F1PhasePt =>
        (O u.1).u1Torsor i j (-1) u.2.1 u.2.2) (L i j)) →
      (∀ p : H1SkyHomogeneousPtV1 E, p.1 ∈ P → p.2.1 ≠ 0 → p.2.2 ≠ 0 →
        ∃ i : ι, (∀ᶠ q in 𝓝 p, AtlasInChart (O q.1.1).OY (Qh q) i) ∧
          AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 E => atlasCoord (O q.1.1).phiY (Qh q) i) p) →
      (∀ p ∈ P, ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame (O p.1).OY (O p.1).phiY
          (Qh (p,(p1Spinor a z.1,p1Spinor b z.2))) ((O p.1).Q p.2 a b z)) →
      H1RelativeContactSkyCoordinatesV1 B P C Qh

end ProjectiveTwistorEinsteinGerms.Cards
end
