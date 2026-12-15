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



/-- From the inverse map on tangent spaces, determine the actual angular part
of any comparison on a common germ. No angular representative is fixed away
from the central point and no continuity of pointwise choices is assumed. -/
def T_8_1_holomorphic_image_angle_v4 : Prop :=
  ∀ {ι κ : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι) (T : GenerationParam k → RayTuple κ),
    IsIndependentRayFamilyV4 Ω L S → IsIndependentRayFamilyV4 Ω L T →
    ∀ p ∈ Ω,
    (∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
    (∀ a b z i, r4Sees (T p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (T w.1.1) i (r4Chart T a b i w)) ((p,0),z)) →
    ∀ f : R4Base k → MPt, AnalyticAt ℂ f (p,0) →
    (∀ᶠ q in 𝓝 p, f (q,0) = 0 ∧ HasFDerivAt (fun x => f (q,x)) (ContinuousLinearMap.id ℂ MPt) 0) →
    ∀ a b z i, r4Sees (S p) 0 a b z i →
    ∀ c d w j, r4Sees (T p) 0 c d w j →
    (∃ μ : ℂ, μ ≠ 0 ∧ ∀ u,
      skyKod (r4Phi (T p)) (r4Alpha (T p)) (r4Q (T p)) 0 u c d w j =
      μ * skyKod (r4Phi (S p)) (r4Alpha (S p)) (r4Q (S p)) 0 u a b z i) →
    ∃ F : R4Base k × R4Z → R4Z,
      AnalyticAt ℂ F ((p,0),z) ∧ F ((p,0),z) = w ∧
      AnalyticAt ℂ (fun y : R4Base k × R4Z =>
        r4Coord (T y.1.1) (f y.1) c d (F y) j) ((p,0),z) ∧
      ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 ((0 : MPt),z),
        r4Sees (T q) (f (q,y.1)) c d (F ((q,y.1),y.2)) j ∧
        ∀ c' d' w' j', r4Sees (T q) (f (q,y.1)) c' d' w' j' →
        ∀ μ : ℂ, μ ≠ 0 →
        (∀ u, skyKod (r4Phi (T q)) (r4Alpha (T q)) (r4Q (T q)) (f (q,y.1))
            (fderiv ℂ (fun x => f (q,x)) y.1 u) c' d' w' j' =
            μ * skyKod (r4Phi (S q)) (r4Alpha (S q)) (r4Q (S q)) y.1 u a b y.2 i) →
        P1P1Same c d (F ((q,y.1),y.2)) c' d' w'

end ProjectiveTwistorEinsteinGerms.Cards
