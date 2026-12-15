module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


/-- A single calibrated four-chart contact atlas over a neighbourhood of the
whole retained product, with one positive radius of complete skies. Both
the contact map and its clock come from the selected Cartan witness. -/
def T_9_12_generated_common_calibrated_sky_v1 : Prop :=
  ∀ {P : GenerationPresentation} (_hP : IsGenerationPresentation P) (src : TracedRootedClockSkySource P)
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
    let I := closedBall (0 : ℂ × ℂ) 1
    ∃ (W : Set F) (δ r : ℝ) (V : Set P9Pt) (L : K5Chart → K5Chart → Set P9Pt)
        (C : F → CalibratedAffineTuple K5Chart)
        (Y : K5Chart → F × MPt → ℂ × ℂ → P9Pt),
      let E := W ×ˢ ball (0 : MPt) δ
      let J := ball (0 : ℂ × ℂ) r
      let R := fun (s : F) i j => {z ∈ V | z ∈ L i j ∧ φ s i j z ∈ V}
      IsOpen W ∧ M ⊆ W ∧ W ⊆ N ∧ 0 < δ ∧ 1 < r ∧
      IsOpen V ∧ {z | CompactModelSky z} ⊆ V ∧ (∀ i, V ⊆ B.D.chart i) ∧
      (∀ i j, IsOpen (L i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ L i j ∧
        (∀ s ∈ N, closure (L i j) ⊆ (X s).2.1 i j) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => φ t.1 i j t.2) (N ×ˢ closure (L i j)) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => c t.1 i j t.2) (N ×ˢ closure (L i j)) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => d t.1 i j t.2) (N ×ˢ closure (L i j))) ∧
      (∀ s ∈ W,
        let Z := C s
        IsCalibratedAffineObject (s.2 * a.label s.1) Z ∧ h4IsDarbouxCalibratedAffine Z ∧
        Z.U = (fun _ => V) ∧ Z.O = R s ∧ Z.phi = φ s ∧ Z.alpha = α s ∧ Z.c = c s ∧
        Z.a = d s ∧ Z.e0 = 1 ∧ Z.beta0 = 1 ∧
        (∃ g, CalibratedAffineRecovers Z g ∧ RayRecoversT (X s) g ∧
          IsMarkedEinsteinGerm (s.2 * a.label s.1) g) ∧
        (∀ i j, R s i j ⊆ (X s).2.1 i j) ∧
        (∀ i j l m (q : F1PhasePt), q ∈ f1ConicSector →
          let z := f1PhaseToContact q
          z ∈ R s i j → z ∈ R s i l → z ∈ R s i m →
          q ∈ D.O i j ∧ q ∈ D.O3 i j l ∧ q ∈ D.O4 i j l m) ∧
        (∀ b e, IsAtlasHolOn Z.O Z.phi (ball (0 : MPt) δ ×ˢ univ)
          (fun y : MPt × (ℂ × ℂ) => Z.Q y.1 b e y.2)) ∧
        ∀ x ∈ ball (0 : MPt) δ, IsSkyAt Z.O Z.phi Z.alpha Z.c Z.Q x) ∧
      (∀ i, AnalyticOnNhd ℂ (fun t => Y i t.1 t.2) (E ×ˢ closedBall (0 : ℂ × ℂ) r) ∧
        (∀ s ∈ W, ∀ q ∈ closedBall (0 : ℂ × ℂ) r, Y i (s,0) q = ![0,0,q.1,0,q.2]) ∧
        (∀ t ∈ E, Set.InjOn (Y i t) (closedBall (0 : ℂ × ℂ) r) ∧ ∀ q ∈ closedBall (0 : ℂ × ℂ) r,
          AtlasSame (X t.1).2.1 (φ t.1) ((X t.1).2.2.2.2.2.1 t.2 i.2 i.1 q) (i,Y i t q))) ∧
      (∀ t ∈ E, let Z := C t.1
        (∀ b e q, ∃ i, AtlasInChart Z.O (Z.Q t.2 b e q) i) ∧
        (∀ i, ∀ q ∈ I, AtlasInChart Z.O (Z.Q t.2 i.2 i.1 q) i) ∧
        (∀ b e q i, AtlasInChart Z.O (Z.Q t.2 b e q) i ↔
          ∃ w ∈ J, P1P1Same b e q i.2 i.1 w ∧ Y i t w ∈ V) ∧
        ∀ b e q i w, P1P1Same b e q i.2 i.1 w →
          AtlasInChart Z.O (Z.Q t.2 b e q) i →
          w ∈ J ∧ Y i t w ∈ V ∧ atlasCoord Z.phi (Z.Q t.2 b e q) i = Y i t w) ∧
      (∀ b e i, let H := {z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ E ∧
          AtlasInChart (C z.1.1).O ((C z.1.1).Q z.1.2 b e z.2) i}
        IsOpen H ∧ AnalyticOnNhd ℂ (fun z => atlasCoord (C z.1.1).phi
          ((C z.1.1).Q z.1.2 b e z.2) i) H) ∧
      (∀ i, ∀ t ∈ E, ∀ v : K5Dir, (v 0,v 1) ∈ closedBall (0 : ℂ × ℂ) r →
        ∀ w : K5Dir, h2Alpha (p9ToH2Pt (Y i t (v 0,v 1)))
          (fderiv ℂ (fun z : K5Dir => p9ToH2Pt (Y i t (z 0,z 1))) v w) = 0) ∧
      ∀ i, ∀ s ∈ M, ∀ q ∈ I,
        AnalyticAt ℂ (h5AN49PositionClock P u.W B i) (s,0,q) ∧
        (fun t : MPt × (ℂ × ℂ) => (C s).tau t.1 i.2 i.1 t.2 i) =ᶠ[𝓝 (0,q)]
          fun t => h5AN49PositionClock P u.W B i (s,t)

end ProjectiveTwistorEinsteinGerms.Cards
end
