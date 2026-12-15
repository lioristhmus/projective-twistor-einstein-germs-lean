module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- Openness of completeness for a family of Darboux sky germs. The fibrewise
germ of the Kodaira isomorphism is given by the original incidence predicate.
The conclusion has a genuinely common point-neighbourhood. -/
def T_h_1_uniform_native_sky_completeness_v1 : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] (C : A → CalibratedAffineTuple K5Chart)
    (M : Set A) (W : Set (A × MPt)),
    let D := fun b c i => {u : (A × MPt) × (ℂ × ℂ) |
      u.1 ∈ W ∧ AtlasInChart (C u.1.1).O ((C u.1.1).Q u.1.2 b c u.2) i}
    IsCompact M → IsOpen W → M ×ˢ {(0 : MPt)} ⊆ W →
    (∀ b c i, IsOpen (D b c i) ∧ AnalyticOnNhd ℂ
      (fun u => atlasCoord (C u.1.1).phi ((C u.1.1).Q u.1.2 b c u.2) i) (D b c i)) →
    (∀ s ∈ W, let Z := C s.1
      IsSkyIncidence Z.U Z.O Z.phi Z.alpha Z.c Z.Q ∧
      h4IsDarbouxCalibratedAffine Z ∧
      IsSkyChartCompatible Z.O Z.phi (Z.Q s.2) ∧
      IsSkyEmbedding Z.O Z.phi (Z.Q s.2) ∧
      (∀ a b z j, AtlasInChart Z.O (Z.Q s.2 a b z) j → ∀ w : ℂ × ℂ,
        Z.alpha j (atlasCoord Z.phi (Z.Q s.2 a b z) j)
          (fderiv ℂ (fun z' => atlasCoord Z.phi (Z.Q s.2 a b z') j) z w) = 0) ∧
      (∀ a b z j, AtlasInChart Z.O (Z.Q s.2 a b z) j →
        Function.Surjective (fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
          atlasCoord Z.phi (Z.Q y.1 a b y.2) j) (s.2,z))) ∧
      (∀ a b q, ∃ i, AtlasInChart Z.O (Z.Q s.2 a b q) i) ∧
      ∀ (i : K5Chart) (q : ℂ × ℂ), q ∈ closedBall 0 1 → AtlasInChart Z.O (Z.Q s.2 i.2 i.1 q) i) →
    ∃ (Ω : Set A) (δ : ℝ), IsOpen Ω ∧ M ⊆ Ω ∧ 0 < δ ∧ Ω ×ˢ ball (0 : MPt) δ ⊆ W ∧
      ∀ s ∈ Ω ×ˢ ball (0 : MPt) δ, let Z := C s.1
        IsSkyAt Z.O Z.phi Z.alpha Z.c Z.Q s.2

end ProjectiveTwistorEinsteinGerms.Cards
end
