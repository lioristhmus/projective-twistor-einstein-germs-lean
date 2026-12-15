module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_actual_five_point_polarization_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology

abbrev H1SkyHomogeneousPtV1 (E : Type) :=
  (E × MPt) × ((SpinIndex → ℂ) × (SpinIndex → ℂ))

/-- Original relative contact chart and overlap in the fixed coordinate spaces. -/
def h1RelativeContactChartV1 {E ι : Type} (B : Set E) (C : E → CalibratedAffineTuple ι)
    (i : ι) : Set (E × (Fin 5 → ℂ)) :=
  {p | p.1 ∈ B ∧ p.2 ∈ (C p.1).U i}

def h1RelativeContactOverlapV1 {E ι : Type} (B : Set E) (C : E → CalibratedAffineTuple ι)
    (i j : ι) : Set (E × (Fin 5 → ℂ)) :=
  {p | p.1 ∈ B ∧ p.2 ∈ (C p.1).O i j}

/-- The actual homogeneous presentation of the original relative sky family.
The comparison to the given sky is in the original ambient atlas. -/
structure H1RelativeContactSkyCoordinatesV1 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Set E) (P : Set (E × MPt)) (C : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)) : Prop where
  open_base : IsOpen P
  parent : P ⊆ B ×ˢ univ
  atlas : ∀ p ∈ P, IsHoloAtlas 5 (C p.1).U (C p.1).O (C p.1).phi
  sky : ∀ p ∈ P, IsSkyAt (C p.1).O (C p.1).phi (C p.1).alpha (C p.1).c (C p.1).Q p.2
  torsor : ∀ p ∈ P, IsCalibratedAffineTorsor (C p.1).U (C p.1).O (C p.1).phi (C p.1).c (C p.1).a
  overlap_open : ∀ i j, IsOpen (h1RelativeContactOverlapV1 B C i j)
  transition_an : ∀ i j, AnalyticOnNhd ℂ (fun p : E × (Fin 5 → ℂ) => (C p.1).phi i j p.2)
    (h1RelativeContactOverlapV1 B C i j)
  alpha_an : ∀ i, AnalyticOnNhd ℂ (fun p : E × (Fin 5 → ℂ) => (C p.1).alpha i p.2)
    (h1RelativeContactChartV1 B C i)
  shift_an : ∀ i j, AnalyticOnNhd ℂ (fun p : E × (Fin 5 → ℂ) => (C p.1).a i j p.2)
    (h1RelativeContactOverlapV1 B C i j)
  homogeneous_read : ∀ p : H1SkyHomogeneousPtV1 E, p.1 ∈ P → p.2.1 ≠ 0 → p.2.2 ≠ 0 →
    ∃ i : ι, (∀ᶠ q in 𝓝 p, AtlasInChart (C q.1.1).O (Qh q) i) ∧
      AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 E => atlasCoord (C q.1.1).phi (Qh q) i) p
  same_sky : ∀ p ∈ P, ∀ (a b : Bool) (z : ℂ × ℂ),
    AtlasSame (C p.1).O (C p.1).phi (Qh (p,(p1Spinor a z.1,p1Spinor b z.2))) ((C p.1).Q p.2 a b z)

end ProjectiveTwistorEinsteinGerms.Cards

end
