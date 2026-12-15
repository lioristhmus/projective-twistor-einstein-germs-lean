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



/-- The actual image in the target atlas is jointly holomorphic. The
representative K is fixed before varying the parameter or choosing a
pointwise comparison. Its germs on the whole incidence and in the contact
chart agree with *every* lifting of the given base germ. -/
def T_8_1_joint_ray_comparison_v4 : Prop :=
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
    (∃ h : RayHom ι κ, IsRayComparisonT (S p) (T p) h ∧
      h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (p,x))) →
    ∀ a b z i, r4Sees (S p) 0 a b z i →
    let y := r4Coord (S p) 0 a b z i
    ∃ (c d : Bool) (w : R4Z) (j : κ) (F : R4Base k × R4Z → R4Z) (K : GenerationParam k × R4Y → R4Y),
      r4Sees (T p) 0 c d w j ∧
      AnalyticAt ℂ F ((p,0),z) ∧ F ((p,0),z) = w ∧
      AnalyticAt ℂ K (p,y) ∧ K (p,y) = r4Coord (T p) 0 c d w j ∧
      ∀ᶠ q in 𝓝 p, ∀ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h →
        h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) →
        (∀ᶠ u : MPt × R4Z in 𝓝 (0,z),
          let s := r4Coord (S q) u.1 a b u.2 i
          let t := F ((q,u.1),u.2)
          r4Sees (S q) u.1 a b u.2 i ∧ r4Sees (T q) (f (q,u.1)) c d t j ∧
          AtlasMapsTo (r4O (S q)) (r4Phi (S q)) (r4O (T q)) (r4Phi (T q))
            h.2.1 h.2.2.2.1 (i,s) (j,r4Coord (T q) (f (q,u.1)) c d t j)) ∧
        ∀ᶠ y' in 𝓝 (r4Coord (S q) 0 a b z i),
          AtlasMapsTo (r4O (S q)) (r4Phi (S q)) (r4O (T q)) (r4Phi (T q))
            h.2.1 h.2.2.2.1 (i,y') (j,K (q,y'))

end ProjectiveTwistorEinsteinGerms.Cards
