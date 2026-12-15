module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- Shrinking the ambient chart, and thickening the angular square,
simultaneously over a compact parameter set. The last assertion prevents
additional unbounded representatives in an active affine chart. -/
def T_h_1_uniform_native_sky_buffers_v1 : Prop :=
  ∀ {A : Type} [TopologicalSpace A] (M : Set A) (K V : Set P9Pt)
    (U : K5Chart → Set (A × (ℂ × ℂ)))
    (Y : K5Chart → A → ℂ × ℂ → P9Pt)
    (L : K5Chart → K5Chart → Set P9Pt)
    (φ : K5Chart → K5Chart → A → P9Pt → P9Pt),
    let I := closedBall (0 : ℂ × ℂ) 1
    IsCompact M → IsCompact K → IsOpen V → K ⊆ V →
    (∀ i, IsOpen (U i) ∧ M ×ˢ I ⊆ U i ∧
      ∀ s ∈ M, ∀ q ∈ I, Y i s q ∈ K ∧ ContinuousAt (fun t : A × (ℂ × ℂ) => Y i t.1 t.2) (s,q)) →
    (∀ i j, ∀ s ∈ M, ∀ z ∈ closure (L i j),
      ContinuousAt (fun t : A × P9Pt => φ i j t.1 t.2) (s,z)) →
    (∀ i j, ∀ s ∈ M, ∀ q ∈ I, ∀ q' ∈ I, P1P1Same i.2 i.1 q j.2 j.1 q' →
      ∀ᶠ t : A × ((ℂ × ℂ) × (ℂ × ℂ)) in 𝓝 (s,q,q'),
        P1P1Same i.2 i.1 t.2.1 j.2 j.1 t.2.2 →
        Y i t.1 t.2.1 ∈ L i j ∧ φ i j t.1 (Y i t.1 t.2.1) = Y j t.1 t.2.2) →
    (∀ i j, ∀ s ∈ M, ∀ q ∈ I, Y i s q ∈ closure (L i j) →
      φ i j s (Y i s q) ∈ K → ∃ q' ∈ I, P1P1Same i.2 i.1 q j.2 j.1 q') →
    ∃ (W : Set A) (V' : Set P9Pt) (r : ℝ),
      IsOpen W ∧ M ⊆ W ∧ IsOpen V' ∧ K ⊆ V' ∧ V' ⊆ V ∧ 1 < r ∧
      ∀ s ∈ W, ∀ i,
        (∀ q ∈ closedBall (0 : ℂ × ℂ) r, (s,q) ∈ U i) ∧
        (∀ q ∈ I, Y i s q ∈ V') ∧
        (∀ j, ∀ q ∈ ball (0 : ℂ × ℂ) r, ∀ q' ∈ ball (0 : ℂ × ℂ) r,
          P1P1Same i.2 i.1 q j.2 j.1 q' →
          Y i s q ∈ L i j ∧ φ i j s (Y i s q) = Y j s q') ∧
        ∀ j, ∀ q ∈ I, Y i s q ∈ L i j → φ i j s (Y i s q) ∈ V' →
          ∃ q' ∈ ball (0 : ℂ × ℂ) r, P1P1Same i.2 i.1 q j.2 j.1 q'

end ProjectiveTwistorEinsteinGerms.Cards
end
