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



/-- Local coordinates of the **same** lifted sky in the contact-dual frames.
The reading is joint in the parameter, point and angle and independent of
all auxiliary choices in the fibre. -/
def T_8_1_joint_calibrated_affine_clock_v4 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι), IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω,
    (∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
    ∀ a b z i, r4Sees (S p) 0 a b z i →
    ∃ (j : FixedTangent.Index) (τ : R4Base k × R4Z → ℂ),
      skyKod (r4Phi (S p)) (r4Alpha (S p)) (r4Q (S p)) 0 (Pi.single j 1) a b z i ≠ 0 ∧
      AnalyticAt ℂ τ ((p,0),z) ∧
      ∃ W ∈ 𝓝 z,
      ∀ᶠ q in 𝓝 p, ∀ V Tcal, IsContactDualTranslation (S q) V Tcal →
      ∀ F A u v H, (∀ᶠ x in 𝓝 (0 : MPt),
        IsRayFrameAt (r4O (S q)) (r4Phi (S q)) (r4Q (S q))
          (r4G (S q)) (r4H (S q)) (r4I (S q)) (r4Y (S q)) (r4T (S q))
          F A u v H x) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ z' ∈ W,
        r4Sees (S q) x a b z' i →
        r4Coord (S q) x a b z' i ∈ V i →
        ∑ l, v x l • F x l a b z' i =
          r4Y (S q) i (r4Coord (S q) x a b z' i) +
            τ ((q,x),z') • Tcal i (r4Coord (S q) x a b z' i)

end ProjectiveTwistorEinsteinGerms.Cards
