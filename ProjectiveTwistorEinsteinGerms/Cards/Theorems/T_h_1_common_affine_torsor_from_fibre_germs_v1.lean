module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The same stored affine shifts have common charts on the compact
parameter and amplitude set. The calibrated representatives at individual
parameters may have arbitrarily small domains. Their cocycle identities
propagate to a common ball from the marked germs. -/
def T_h_1_common_affine_torsor_from_fibre_germs_v1 : Prop :=
  ∀ {A : Type} [TopologicalSpace A] (M Ω : Set A) (V₀ : Set P9Pt)
    (D : K5Chart → K5Chart → Set P9Pt)
    (U : A → K5Chart → Set P9Pt) (O : A → K5Chart → K5Chart → Set P9Pt)
    (φ : A → K5Chart → K5Chart → P9Pt → P9Pt)
    (α : A → K5Chart → P9Pt → P9Pt →L[ℂ] ℂ) (c a : A → K5Chart → K5Chart → P9Pt → ℂ)
    (G : K5Chart → K5Chart → K5Chart → K5Chart → Set (A × P9Pt)),
    let K := {z | CompactModelSky z}
    IsCompact M → IsOpen Ω → M ⊆ Ω → M.Nonempty → IsOpen V₀ → K ⊆ V₀ →
    (∀ i j, IsOpen (D i j)) → (∀ i, V₀ ⊆ D i i) →
    (∀ p ∈ Ω, IsHoloAtlas 5 (U p) (O p) (φ p) ∧
      IsHoloContact (U p) (O p) (φ p) (α p) (c p)) →
    (∀ i j, ∀ p ∈ Ω, closure (D i j) ⊆ O p i j) →
    (∀ i j, ∀ p ∈ Ω, ∀ z ∈ closure (D i j),
      ContinuousAt (fun s : A × P9Pt => φ s.1 i j s.2) (p,z)) →
    (∀ i j, ∀ z, CompactModelSkyOverlap i j z → z ∈ D i j) →
    (∀ i j l m, IsOpen (G i j l m) ∧ ∀ p ∈ M, ∀ z, CompactModelSkyOverlap i j z →
      CompactModelSkyOverlap i l z → CompactModelSkyOverlap i m z → (p,z) ∈ G i j l m) →
    (∀ i j, ∀ p ∈ Ω, AnalyticOnNhd ℂ (φ p i j) (D i j) ∧
      AnalyticOnNhd ℂ (a p i j) (D i j) ∧ AnalyticOnNhd ℂ (c p i j) (D i j)) →
    (∀ p ∈ Ω, ∃ (Λ : ℂ) (C : CalibratedAffineTuple K5Chart), IsCalibratedAffineObject Λ C ∧
      C.phi = φ p ∧ C.c = c p ∧
      C.O = (fun i j => O p i j ∩ C.U i ∩ (φ p i j) ⁻¹' C.U j) ∧
      (∀ i j, EqOn (a p i j) (C.a i j) (C.O i j)) ∧
      (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
        AtlasInChart C.O (C.Q 0 i.2 i.1 q) i ∧
        atlasCoord C.phi (C.Q 0 i.2 i.1 q) i = ![0,0,q.1,0,q.2])) →
    ∃ (B : Set A) (V : Set P9Pt),
      let R := fun p i j => {z ∈ V | z ∈ D i j ∧ φ p i j z ∈ V}
      IsOpen B ∧ M ⊆ B ∧ B ⊆ Ω ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ V₀ ∧
      (∀ i j, IsOpen {t : A × P9Pt | t.1 ∈ B ∧ t.2 ∈ R t.1 i j}) ∧
      (∀ p ∈ B, (∀ i, V ⊆ U p i) ∧ (∀ i j, R p i j ⊆ O p i j) ∧
        IsHoloAtlas 5 (fun _ => V) (R p) (φ p) ∧
        IsHoloContact (fun _ => V) (R p) (φ p) (α p) (c p) ∧
        IsCalibratedAffineTorsor (fun _ => V) (R p) (φ p) (c p) (a p) ∧
        ∀ i j l m, ∀ z ∈ R p i j, z ∈ R p i l → z ∈ R p i m → (p,z) ∈ G i j l m)

end ProjectiveTwistorEinsteinGerms.Cards

end
