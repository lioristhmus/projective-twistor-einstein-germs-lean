module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_moving_return_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Extract a visible test box from the comparison, keeping both arrows.
On any compact subfamily one finite choice of such boxes covers every
moving core point at once, up to a uniform positive radius. -/
def T_h_4_finite_return_boxes_v6 : Prop :=
  (∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (a b : H3JointVertexV5 (D × MPt))
    (p₀ : D) (v u : H3ModQ) (ct cs : (D × MPt) → ℂ),
    H4MovingReturnAtV6 O Z f h i j a b p₀ v u ct cs →
    ∃ W, IsOpen W ∧ ((p₀,(0 : MPt)),v) ∈ W ∧ H4MovingReturnBoxV6 O Z f h i j a b p₀ v u ct cs W) ∧
  (∀ {D I : Type} [NormedAddCommGroup D] [Fintype I]
     (core : I → Set ((D × MPt) × H3ModQ)) (K : Set D)
     (good : I → Set ((D × MPt) × H3ModQ) → Prop),
    (∀ l, IsCompact (core l)) → IsCompact K →
    (∀ b ∈ K, ∀ l v, ((b,(0 : MPt)),v) ∈ core l →
      ∃ W, IsOpen W ∧ ((b,(0 : MPt)),v) ∈ W ∧ good l W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ l, ∃ A : Finset (Set ((D × MPt) × H3ModQ)),
      (∀ U ∈ A, IsOpen U ∧ good l U) ∧
      ∀ b ∈ K, ∀ x ∈ closedBall (0 : MPt) δ, ∀ v, ((b,x),v) ∈ core l →
        ∃ U ∈ A, closedBall ((b,x),v) δ ⊆ U) ∧
  ∀ {D I : Type} [MetricSpace D] (K : Set D) (s : Finset I) (U : I → Set D),
    IsCompact K → (∀ t ∈ s, IsOpen (U t)) → K ⊆ ⋃ t ∈ s, U t →
    ∃ P : Finset (Set D), (∀ V ∈ P, IsCompact V ∧ ∃ t ∈ s, V ⊆ K ∩ U t) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ K, ∃ V ∈ P, K ∩ closedBall b ρ ⊆ V

end ProjectiveTwistorEinsteinGerms.Cards

end
