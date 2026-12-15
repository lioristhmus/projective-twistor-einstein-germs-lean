module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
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


/-- The four corners and the all-ones point determine the Segre frame up to
one common normalization. This supplies a local holomorphic inverse to
projective Kodaira evaluation on varying skies in an independent atlas. -/
def T_8_1_joint_kodaira_inverse_v4 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι),
    IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω,
    (∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
    let K := fun (a b : Bool) (i : ι) (w : R4Base k × R4Z) (v : MPt) =>
      skyKod (r4Phi (S w.1.1)) (r4Alpha (S w.1.1)) (r4Q (S w.1.1)) w.1.2 v a b w.2 i
    (∀ a b z i, r4Sees (S p) 0 a b z i →
      ∀ j, AnalyticAt ℂ (fun w => K a b i w (Pi.single j 1)) ((p,0),z)) ∧
    ∃ R : R4Base k → FixedTangent.Index → MPt,
      AnalyticAt ℂ R (p,0) ∧
      ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
        ∀ a b z i, r4Sees (S q) x a b z i →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ j, K a b i ((q,x),z) (R (q,x) j) = c * nullDir (a,b) z j

end ProjectiveTwistorEinsteinGerms.Cards
