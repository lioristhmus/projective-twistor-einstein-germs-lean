module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- Simultaneous angular refinement near the central sky. The smaller closed
cells cover the four labelled unit bidiscs; a single spatial radius works
for every chart and every retained parameter. Each local construction G
can still choose its own parameter neighbourhood. -/
def T_h_1_finite_uniform_angular_cover_v1 : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] (M Ω : Set F) (δ : ℝ)
    (V : Set P9Pt) (Y : K5Chart → F × MPt → ℂ × ℂ → P9Pt)
    (G : K5Chart → Set P9Pt → Set (F × MPt) → Prop),
    let c := fun q : ℂ × ℂ => (![0,0,q.1,0,q.2] : P9Pt)
    let I := closedBall (0 : ℂ × ℂ) 1
    let E := Ω ×ˢ ball (0 : MPt) δ
    IsCompact M → IsOpen Ω → M ⊆ Ω → 0 < δ → IsOpen V → MapsTo c I V →
    (∀ i, ContinuousOn (fun t => Y i t.1 t.2) (E ×ˢ I)) →
    (∀ i, ∀ s ∈ M, ∀ q ∈ I, Y i (s,0) q = c q) →
    (∀ i, ∀ q ∈ I, ∀ s ∈ M, ∃ W : Set (F × MPt), IsOpen W ∧ (s,0) ∈ W ∧ W ⊆ E ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ U : Set P9Pt, U ⊆ ball (c q) ρ → G i U W) →
    ∃ (n : ℕ) (ref : Fin n → K5Chart) (U : Fin n → Set P9Pt)
        (K : Fin n → Set (ℂ × ℂ)) (A : Set F) (d : ℝ),
      IsOpen A ∧ M ⊆ A ∧ A ⊆ Ω ∧ 0 < d ∧ d ≤ δ ∧
      (∀ i, ∀ q ∈ I, ∃ j, ref j = i ∧ q ∈ K j) ∧
      (∀ j, IsOpen (U j) ∧ U j ⊆ V ∧ IsCompact (K j) ∧ K j ⊆ I ∧
        ∀ t ∈ A ×ˢ ball (0 : MPt) d, MapsTo (Y (ref j) t) (K j) (U j)) ∧
      ∀ s ∈ A, ∀ j, ∃ W, IsOpen W ∧ ({s} : Set F) ×ˢ ball (0 : MPt) d ⊆ W ∧ W ⊆ E ∧
        G (ref j) (U j) W

end ProjectiveTwistorEinsteinGerms.Cards
end
