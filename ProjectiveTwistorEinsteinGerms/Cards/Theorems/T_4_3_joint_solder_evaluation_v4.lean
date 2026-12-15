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

/-- The actual evaluation of the affine position and solder form on the
whole incidence along the mark is holomorphic, simultaneously for the
parameter and angular variables. The result agrees with *any* fibrewise
regular reading and does not assume a joint choice of such readings. -/
def T_4_3_joint_solder_evaluation_v4 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι),
    IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω,
    ∃ (Z : Bool → Bool → ι → R4Base k × R4Z → R4V)
      (B : Bool → Bool → ι → FixedTangent.Index → R4Base k × R4Z → R4V),
      (∀ a b z i, r4Sees (S p) 0 a b z i →
        AnalyticAt ℂ (Z a b i) ((p,0),z) ∧
        ∀ j, AnalyticAt ℂ (B a b i j) ((p,0),z)) ∧
      ∀ᶠ q in 𝓝 p, ∀ F A u v H,
        (∀ᶠ x in 𝓝 (0 : MPt),
          IsRayFrameAt (r4O (S q)) (r4Phi (S q)) (r4Q (S q))
            (r4G (S q)) (r4H (S q)) (r4I (S q)) (r4Y (S q)) (r4T (S q))
            F A u v H x) →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, r4Sees (S q) x a b z i →
          Z a b i ((q,x),z) = ∑ l, v x l • F x l a b z i ∧
            ∀ j, B a b i j ((q,x),z) =
              ∑ l, rayTheta A v x (Pi.single j 1) l • F x l a b z i

end ProjectiveTwistorEinsteinGerms.Cards
