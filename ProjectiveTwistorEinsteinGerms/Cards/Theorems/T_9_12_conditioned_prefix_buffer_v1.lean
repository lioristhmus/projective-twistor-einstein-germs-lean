module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_conditioned_diagram_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Definition 2.1, L168, and the finite restrictions used in Theorem 9.12.
On a compact parameter-amplitude set and a compact set of starting points,
every admissible path has a positive radius for simultaneous perturbation
of both inputs and for all parent balls along the resulting path. The maps
are unchanged. For the specified paths one radius works for the whole list
on compact subsets of their respective composite domains. -/
def T_9_12_conditioned_prefix_buffer_v1 : Prop :=
  ∀ {k : ℕ} {V E U C : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C),
    IsConditionedFiniteDiagram a Tin D →
    ∀ K : Set (GenerationParam k × ℂ), IsCompact K →
      K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin →
      (∀ (u w : V) (path : DiagramPath D.src D.tgt u w) (Z : Set (Fin (D.dim u) → ℂ)),
        IsCompact Z → (∀ p ∈ K, ∀ z ∈ Z, PathAdmissibleOn D p.1 p.2 path z) →
        ∃ b : ℝ, 0 < b ∧ ∀ p ∈ K, ∀ z ∈ Z,
          ∀ q ∈ Metric.ball p b, ∀ x ∈ Metric.ball z b,
            PathAdmissibleOn { D with parent := fun v => {y | Metric.ball y b ⊆ D.parent v} }
              q.1 q.2 path x ∧
            Metric.ball (pathEval D q.1 q.2 path x) b ⊆ D.parent w) ∧
      (∀ Z : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℂ),
        (∀ c, IsCompact (Z c) ∧ Z c ⊆ D.compDomain c) →
        ∃ b : ℝ, 0 < b ∧ ∀ c, ∀ p ∈ K, ∀ z ∈ Z c,
          ∀ q ∈ Metric.ball p b, ∀ x ∈ Metric.ball z b,
            PathAdmissibleOn { D with parent := fun v => {y | Metric.ball y b ⊆ D.parent v} }
              q.1 q.2 (D.compPath c) x ∧
            Metric.ball (pathEval D q.1 q.2 (D.compPath c) x) b ⊆ D.parent (D.compEnd c))

end ProjectiveTwistorEinsteinGerms.Cards
end
