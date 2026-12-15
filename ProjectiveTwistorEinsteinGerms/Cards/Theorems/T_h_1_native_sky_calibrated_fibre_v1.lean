module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- At a fixed passive parameter the uniform sky atlas agrees as a germ
with the original calibrated fibre. The width of this germ is allowed to
depend on the parameter. The new representative uses the old lift and the
literal stored translations. -/
def T_h_1_native_sky_calibrated_fibre_v1 : Prop :=
  ∀ (Λ : ℂ) (C : CalibratedAffineTuple K5Chart)
    (D : K5Chart → Set P9Pt) (R : K5Chart → K5Chart → Set P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (V : Set P9Pt) (O : K5Chart → K5Chart → Set P9Pt)
    (Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (A : K5Chart → K5Chart → P9Pt → ℂ)
    (W : Set MPt) (r : ℝ) (Y : K5Chart → MPt → ℂ × ℂ → P9Pt),
    let K := closedBall (0 : ℂ × ℂ) r
    IsCalibratedAffineObject Λ C →
    IsHoloAtlas 5 D R C.phi →
    (∀ᶠ x in 𝓝 (0 : MPt), IsSkyChartCompatible R C.phi (Q₀ x)) →
    C.O = (fun i j => R i j ∩ C.U i ∩ (C.phi i j) ⁻¹' C.U j) →
    (∀ a b q i, AtlasInChart R (Q₀ 0 a b q) i →
      atlasCoord C.phi (Q₀ 0 a b q) i ∈ C.U i) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q, AtlasSame R C.phi (C.Q x a b q) (Q₀ x a b q)) →
    (∀ i j z, z ∈ C.O i j → A i j z = C.a i j z) →
    IsHoloAtlas 5 (fun _ => V) O C.phi →
    IsHoloContact (fun _ => V) O C.phi C.alpha C.c →
    IsCalibratedAffineTorsor (fun _ => V) O C.phi C.c A →
    W ∈ 𝓝 (0 : MPt) →
    (∀ a b, IsAtlasHolOn O C.phi (W ×ˢ univ)
      (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)) →
    (∀ i q, q ∈ K → ContinuousAt (fun t : MPt × (ℂ × ℂ) => Y i t.1 t.2) (0,q)) →
    (∀ x ∈ W, IsSkyChartCompatible O C.phi (Q x) ∧
      (∀ i q, q ∈ K → AtlasSame R C.phi (Q₀ x i.2 i.1 q) (i,Y i x q)) ∧
      ∀ a b q i, AtlasInChart O (Q x a b q) i →
        ∃ w ∈ K, P1P1Same a b q i.2 i.1 w ∧ atlasCoord C.phi (Q x a b q) i = Y i x w) →
    IsCalibratedAffineObject Λ { C with U := fun _ => V, O := O, Q := Q, a := A } ∧
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q i, AtlasInChart O (Q x a b q) i →
      AtlasInChart C.O (C.Q x a b q) i ∧
        atlasCoord C.phi (Q x a b q) i = atlasCoord C.phi (C.Q x a b q) i

end ProjectiveTwistorEinsteinGerms.Cards
end
