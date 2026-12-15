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

/-- On a joint incidence, recover the one-form from observations of the
derivative of a section along the actual ray fibres. The readout does
not require a joint choice of a pointwise regular-normal frame or of
a right inverse on a whole parameter domain. -/
def T_4_3_joint_solder_observation_v4 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι),
    IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω, ∀ E, HasJointRayEvaluationV4 S p E →
    ∀ Z : Bool → Bool → ι → R4Base k × R4Z → R4V,
    (∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (Z a b i) ((p,0),z)) →
    ∃ M : R4Base k → FixedTangent.Index × Fin 6 → ℂ,
      AnalyticAt ℂ M (p,0) ∧
      ∀ᶠ t in 𝓝 (p,(0 : MPt)), ∀ C : FixedTangent.Index × Fin 6 → ℂ,
        (∀ a b z i, r4Sees (S t.1) t.2 a b z i →
          ∀ v : MPt × R4Z,
          fderiv ℂ (fun y : MPt × R4Z => r4Coord (S t.1) y.1 a b y.2 i) (t.2,z) v = 0 →
          ∑ m, (∑ j, v.1 j * C (j,m)) • E t m a b z i =
            fderiv ℂ (fun y : MPt × R4Z => Z a b i ((t.1,y.1),y.2)) (t.2,z) v) →
        M t = C

end ProjectiveTwistorEinsteinGerms.Cards
