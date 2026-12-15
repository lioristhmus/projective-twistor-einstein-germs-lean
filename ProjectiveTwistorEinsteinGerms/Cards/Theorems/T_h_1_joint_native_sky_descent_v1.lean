module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- Local fibrewise sky comparisons extend to an open joint domain, with
affine coordinates bounded in each retained chart. Only the germ at the
centre of each individual fibre is needed for chart compatibility. -/
def T_h_1_joint_native_sky_descent_v1 : Prop :=
  ∀ {A : Type} [TopologicalSpace A] (M Ω : Set A) (V : Set P9Pt)
    (U : K5Chart → Set ((A × MPt) × (ℂ × ℂ)))
    (Y : K5Chart → A × MPt → ℂ × ℂ → P9Pt)
    (L : K5Chart → K5Chart → Set P9Pt)
    (φ : K5Chart → K5Chart → A → P9Pt → P9Pt)
    (D : A → K5Chart → Set P9Pt) (O : A → K5Chart → K5Chart → Set P9Pt)
    (Q : A → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt),
    let I := closedBall (0 : ℂ × ℂ) 1
    let K := {z : P9Pt | CompactModelSky z}
    IsCompact M → IsOpen Ω → M ⊆ Ω → IsCompact K → IsOpen V → K ⊆ V →
    (∀ i, IsOpen (U i) ∧ (M ×ˢ {(0 : MPt)}) ×ˢ I ⊆ U i ∧
      ∀ s q, (s,q) ∈ U i →
        ContinuousAt (fun t : (A × MPt) × (ℂ × ℂ) => Y i t.1 t.2) (s,q) ∧
        AnalyticAt ℂ (fun x => Y i (s.1,x) q) s.2 ∧
        (s.2 = 0 → Y i s q = ![0,0,q.1,0,q.2]) ∧
        AtlasSame (O s.1) (fun i j => φ i j s.1) (Q s.1 s.2 i.2 i.1 q) (i,Y i s q)) →
    (∀ i j, IsOpen (L i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ L i j ∧
      ∀ p ∈ Ω, ∀ z ∈ closure (L i j),
        z ∈ O p i j ∧ ContinuousAt (fun t : A × P9Pt => φ i j t.1 t.2) (p,z) ∧
        AnalyticAt ℂ (φ i j p) z) →
    (∀ p ∈ Ω, IsHoloAtlas 5 (D p) (O p) (fun i j => φ i j p) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), IsSkyChartCompatible (O p) (fun i j => φ i j p) (Q p x)) ∧
      IsSkyEmbedding (O p) (fun i j => φ i j p) (Q p 0) ∧
      ∀ i j z, z ∈ K → z ∈ O p i j → φ i j p z ∈ K → CompactModelSkyOverlap i j z) →
    ∃ (W : Set (A × MPt)) (V' : Set P9Pt) (r : ℝ),
      IsOpen W ∧ M ×ˢ {(0 : MPt)} ⊆ W ∧ W ⊆ Ω ×ˢ univ ∧ IsOpen V' ∧ K ⊆ V' ∧ V' ⊆ V ∧ 1 < r ∧
      ∀ s ∈ W, ∀ i,
        (∀ q ∈ closedBall (0 : ℂ × ℂ) r, (s,q) ∈ U i) ∧
        (∀ q ∈ I, Y i s q ∈ V') ∧
        (∀ j, ∀ q ∈ ball (0 : ℂ × ℂ) r, ∀ q' ∈ ball (0 : ℂ × ℂ) r,
          P1P1Same i.2 i.1 q j.2 j.1 q' →
          Y i s q ∈ L i j ∧ φ i j s.1 (Y i s q) = Y j s q') ∧
        ∀ j, ∀ q ∈ I, Y i s q ∈ L i j → φ i j s.1 (Y i s q) ∈ V' →
          ∃ q' ∈ ball (0 : ℂ × ℂ) r, P1P1Same i.2 i.1 q j.2 j.1 q'

end ProjectiveTwistorEinsteinGerms.Cards
end
