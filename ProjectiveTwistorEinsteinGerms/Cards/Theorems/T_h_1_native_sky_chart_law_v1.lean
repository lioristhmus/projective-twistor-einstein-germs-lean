module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- An actual sky representative for the reduced ambient atlas. The chart
domains are open jointly with the passive variables. Each visible angle
has the unique finite coordinates of that chart, strictly inside the
enlarged square. In particular this is a statement on the whole quadric. -/
def T_h_1_native_sky_chart_law_v1 : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (W : Set (A × MPt)) (V : Set P9Pt) (r : ℝ)
    (Y : K5Chart → A × MPt → ℂ × ℂ → P9Pt)
    (L : K5Chart → K5Chart → Set P9Pt)
    (φ : A → K5Chart → K5Chart → P9Pt → P9Pt),
    let I := closedBall (0 : ℂ × ℂ) 1
    let J := ball (0 : ℂ × ℂ) r
    let O := fun p i j => {y ∈ V | y ∈ L i j ∧ φ p i j y ∈ V}
    IsOpen W → IsOpen V → 1 < r →
    (∀ s ∈ W, ∀ i,
      (∀ q ∈ J, AnalyticAt ℂ (fun t : (A × MPt) × (ℂ × ℂ) => Y i t.1 t.2) (s,q)) ∧
      (∀ q ∈ I, Y i s q ∈ V) ∧
      (∀ j, ∀ q ∈ J, ∀ q' ∈ J,
        P1P1Same i.2 i.1 q j.2 j.1 q' →
        Y i s q ∈ L i j ∧ φ s.1 i j (Y i s q) = Y j s q') ∧
      ∀ j, ∀ q ∈ I, Y i s q ∈ L i j → φ s.1 i j (Y i s q) ∈ V →
        ∃ q' ∈ J, P1P1Same i.2 i.1 q j.2 j.1 q') →
    ∃ Q : A → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt,
      (∀ s ∈ W, IsSkyChartCompatible (O s.1) (φ s.1) (Q s.1 s.2) ∧
        (∀ a b q,
          let z := Q s.1 s.2 a b q
          z.2 ∈ V ∧ ∃ w ∈ I, P1P1Same a b q z.1.2 z.1.1 w ∧ z.2 = Y z.1 s w) ∧
        (∀ a b q i, AtlasInChart (O s.1) (Q s.1 s.2 a b q) i ↔
          ∃ w ∈ J, P1P1Same a b q i.2 i.1 w ∧ Y i s w ∈ V) ∧
        ∀ a b q i w, P1P1Same a b q i.2 i.1 w →
          AtlasInChart (O s.1) (Q s.1 s.2 a b q) i →
          w ∈ J ∧ Y i s w ∈ V ∧ atlasCoord (φ s.1) (Q s.1 s.2 a b q) i = Y i s w) ∧
      ∀ a b i,
        let U := {t : (A × MPt) × (ℂ × ℂ) |
          t.1 ∈ W ∧ AtlasInChart (O t.1.1) (Q t.1.1 t.1.2 a b t.2) i}
        IsOpen U ∧ AnalyticOnNhd ℂ
          (fun t => atlasCoord (φ t.1.1) (Q t.1.1 t.1.2 a b t.2) i) U

end ProjectiveTwistorEinsteinGerms.Cards
end
