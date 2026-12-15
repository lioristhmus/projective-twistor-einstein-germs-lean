module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_conditioned_diagram_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Metric Set

/-- Preserve the actual family, all markings and each finite operation
on a single product parent containing the full retained disk. The empty
index case also gives the statement with no extra operations prescribed. -/
def T_h_1_common_amplitude_restriction_v1 : Prop :=
  (∀ {k : ℕ} (a : GenerationInput k) (r : ℝ), 1 < r →
    ∃ D : ConditionedDiagramData k Empty Empty Empty Empty, IsConditionedFiniteDiagram a r D) ∧
  ∀ {k : ℕ} {V E U C : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (r : ℝ) (D : ConditionedDiagramData k V E U C)
    (A : Set (GenerationParam k × ℂ)),
    IsGenerationInput a → IsConditionedFiniteDiagram a r D →
    IsOpen A → a.retained ×ˢ closedBall (0 : ℂ) 1 ⊆ A →
    ∃ (W : Set (GenerationParam k)) (Tin : ℝ),
      let b : GenerationInput k := {a with base := W}
      let G := W ×ˢ ball (0 : ℂ) Tin
      1 < Tin ∧ Tin ≤ r ∧ W ⊆ a.base ∧ IsGenerationInput b ∧
      IsConditionedFiniteDiagram b Tin D ∧ G ⊆ A ∧
      (a.retained ×ˢ closedBall (0 : ℂ) 1) ⊆ G ∧
      AnalyticOnNhd ℂ (fun t : GenerationParam k × ℂ => t.2 * a.label t.1) G

end ProjectiveTwistorEinsteinGerms.Cards
end
