module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



/-- Transport a calibrated comparison to any two charts seeing the
corresponding marked points. No saturation hypothesis is imposed on the
domains of the original comparison. The new representative is a composite
of two actual atlas transitions and a chart of this very comparison.
It carries every nearby incidence reading including its affine coordinate. -/
def T_8_1_represented_comparison_v4 : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {l : ℂ}
    {S : RayTuple ι} {T : RayTuple κ} {h : RayHom ι κ},
    IsRayObjectT l S → IsRayObjectT l T → IsRayComparisonT S T h →
    ∀ V W R U, IsContactDualTranslation S V R → IsContactDualTranslation T W U →
    (∀ a b z i, r4Sees S 0 a b z i → r4Coord S 0 a b z i ∈ V i) →
    (∀ a b z i, r4Sees T 0 a b z i → r4Coord T 0 a b z i ∈ W i) →
    ∀ a b z i c d w j, r4Sees S 0 a b z i → r4Sees T 0 c d w j →
    let y := r4Coord S 0 a b z i
    let y' := r4Coord T 0 c d w j
    AtlasMapsTo (r4O S) (r4Phi S) (r4O T) (r4Phi T) h.2.1 h.2.2.2.1 (i,y) (j,y') →
    ∃ A : P81SourceComparison,
      A.IsContactAffine (r4Alpha S i) (r4Alpha T j) ∧ y ∈ A.ray.source ∧ A.ray y = y' ∧
      (∃ (i' : ι) (j' : κ) (P B Q : P81SourceComparison),
        IsCalibratedChartTransition S V R i i' P ∧
        IsProp81ChartComparison S T V R W U h i' j' B ∧
        IsCalibratedChartTransition T W U j j' Q ∧
        A = (P.comp B).comp Q.inverse) ∧
      (∀ r ∈ A.ray.source, AtlasMapsTo (r4O S) (r4Phi S) (r4O T) (r4Phi T)
        h.2.1 h.2.2.2.1 (i,r) (j,A.ray r)) ∧
      ∀ E D u v H E' D' u' v' H',
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt (r4O S) (r4Phi S) (r4Q S) (r4G S)
          (r4H S) (r4I S) (r4Y S) (r4T S) E D u v H x) →
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt (r4O T) (r4Phi T) (r4Q T) (r4G T)
          (r4H T) (r4I T) (r4Y T) (r4T T) E' D' u' v' H' x) →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ z₁ c₁ d₁ w₁,
          r4Sees S x a₁ b₁ z₁ i → r4Sees T (h.1 x) c₁ d₁ w₁ j →
          let r := r4Coord S x a₁ b₁ z₁ i
          let s := r4Coord T (h.1 x) c₁ d₁ w₁ j
          r ∈ A.ray.source → A.ray r = s →
          ∀ τ σ : ℂ, ∑ k, v x k • E x k a₁ b₁ z₁ i = r4Y S i r + τ • R i r →
          ∑ k, v' (h.1 x) k • E' (h.1 x) k c₁ d₁ w₁ j = r4Y T j s + σ • U j s →
          A.affine (r,τ) = (s,σ)

end ProjectiveTwistorEinsteinGerms.Cards
