module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


/-- One native contact atlas for all the parameters and amplitudes, with
one fixed chart domain, full affine shifts and all the original operator
parents. The underlying charts are those of the selected normalization. -/
def T_9_12_generated_common_contact_atlas_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let B := tracedRootedSourceNormalization src a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := D.Ω
    let F := GenerationParam k × ℂ
    let N := Ω ×ˢ ball (0 : ℂ) v.Re
    let M := a.retained ×ˢ closedBall (0 : ℂ) 1
    let X := fun (s : F) => B.ray s.1 s.2
    let φ := fun (s : F) => (X s).2.2.1
    let α := fun (s : F) => (X s).2.2.2.1
    let c := fun (s : F) => (X s).2.2.2.2.1
    let d := fun (s : F) (i j : K5Chart) z => (storedAffine (B.Y s.1 s.2) i j (z,0)).2
    ∃ (W : Set F) (V : Set P9Pt) (L : K5Chart → K5Chart → Set P9Pt),
      let R := fun (s : F) i j => {z ∈ V | z ∈ L i j ∧ φ s i j z ∈ V}
      IsOpen W ∧ M ⊆ W ∧ W ⊆ N ∧ IsOpen V ∧ {z | CompactModelSky z} ⊆ V ∧
      (∀ i, V ⊆ B.D.chart i) ∧
      (∀ i j, IsOpen (L i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ L i j ∧
        (∀ s ∈ N, closure (L i j) ⊆ (X s).2.1 i j) ∧
        IsOpen {t : F × P9Pt | t.1 ∈ W ∧ t.2 ∈ R t.1 i j} ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => φ t.1 i j t.2) (N ×ˢ closure (L i j)) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => c t.1 i j t.2) (N ×ˢ closure (L i j)) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => d t.1 i j t.2) (N ×ˢ closure (L i j))) ∧
      ∀ s ∈ W, IsHoloAtlas 5 (fun _ => V) (R s) (φ s) ∧
        IsHoloContact (fun _ => V) (R s) (φ s) (α s) (c s) ∧
        IsCalibratedAffineTorsor (fun _ => V) (R s) (φ s) (c s) (d s) ∧
        (∀ i j, R s i j ⊆ (X s).2.1 i j) ∧
        (∀ i j l m (q : F1PhasePt), q ∈ f1ConicSector →
          let z := f1PhaseToContact q
          z ∈ R s i j → z ∈ R s i l → z ∈ R s i m →
          q ∈ D.O i j ∧ q ∈ D.O3 i j l ∧ q ∈ D.O4 i j l m)

end ProjectiveTwistorEinsteinGerms.Cards
end
