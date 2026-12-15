module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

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

/-- The affine section of a ray family is jointly holomorphic, even though
the frame witnessing regular normality at each parameter has not been chosen
jointly. The same section agrees as a germ with every such fibrewise reading,
in every chart. -/
def T_4_3_joint_affine_section_v4 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι),
    IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω, ∀ E, HasJointRayEvaluationV4 S p E →
    ∃ X : R4Base k → R4V, AnalyticAt ℂ X (p,0) ∧
      ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
        (∀ a b z i, r4Sees (S q) x a b z i →
          ∃ t : ℂ, ∑ l, X (q,x) l • E (q,x) l a b z i =
            r4Y (S q) i (r4Coord (S q) x a b z i) +
            t • r4T (S q) i (r4Coord (S q) x a b z i)) ∧
        ∀ F A u v H,
          IsRayFrameAt (r4O (S q)) (r4Phi (S q)) (r4Q (S q))
            (r4G (S q)) (r4H (S q)) (r4I (S q)) (r4Y (S q)) (r4T (S q))
            F A u v H x →
          ∀ a b z i, r4Sees (S q) x a b z i →
            ∑ l, X (q,x) l • E (q,x) l a b z i =
              ∑ l, v x l • F x l a b z i

end ProjectiveTwistorEinsteinGerms.Cards
