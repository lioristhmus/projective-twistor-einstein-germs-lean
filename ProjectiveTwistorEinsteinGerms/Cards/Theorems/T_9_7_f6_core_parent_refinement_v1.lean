module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- At one physical parameter, shrink the actual calibrated chart supports
once for all the two-, three- and four-chart tests. The corresponding
cotangent diagrams remain in the prescribed analytic parents at all
nonzero scales. -/
def T_9_7_f6_core_parent_refinement_v1 : Prop :=
  ∀ (Lam : ℂ) (C : CalibratedAffineTuple K5Chart)
    (W : (Fin 4 → K5Chart) → Set F1PhasePt),
    IsCalibratedAffineObject Lam C →
    (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
      AtlasInChart C.O (C.Q 0 i.2 i.1 q) i ∧
      atlasCoord C.phi (C.Q 0 i.2 i.1 q) i = ![0, 0, q.1, 0, q.2]) →
    (∀ d, IsOpen (W d) ∧ f1IsConic (W d)) →
    (∀ d (q : F1PhasePt), q ∈ f1ConicSector →
      (∀ b : Fin 4, CompactModelSkyOverlap (d 0) (d b) (f1PhaseToContact q)) → q ∈ W d) →
    ∃ V : K5Chart → Set P9Pt,
      (∀ i, IsOpen (V i) ∧ {z | CompactModelSky z} ⊆ V i ∧ V i ⊆ C.U i) ∧
      (∀ (a b : Bool) (q : ℂ × ℂ), ∃ i, AtlasInChart C.O (C.Q 0 a b q) i ∧
        atlasCoord C.phi (C.Q 0 a b q) i ∈ V i) ∧
      ∀ d (q : F1PhasePt), q ∈ f1ConicSector →
        (let z := f1PhaseToContact q
         ∀ b : Fin 4, z ∈ C.O (d 0) (d b) ∧ C.phi (d 0) (d b) z ∈ V (d b)) → q ∈ W d

end ProjectiveTwistorEinsteinGerms.Cards

end
