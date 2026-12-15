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



/-- The actual contact-affine lift of a common holomorphic marked base germ.
Joint representatives of all three entries are chosen before varying the
member, before choosing a lift or choosing saturated calibrations. Their
fibre germs are represented by composites of the original comparison
with actual calibrated transitions. The square root is joint on the
same total space, with specified initial sheet. -/
def T_8_1_joint_affine_family_v4 : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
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
    (∀ᶠ q in 𝓝 p, ∃ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h ∧
      h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x))) →
    ∀ a b z i, r4Sees (S p) 0 a b z i →
    let y := fun q => r4Coord (S q) 0 a b z i
    ∃ (c e : Bool) (w : R4Z) (j : κ) (F : R4Base k × R4Z → R4Z)
      (K : GenerationParam k × R4Y → R4Y) (d u : GenerationParam k × R4Y → ℂ),
      r4Sees (T p) 0 c e w j ∧
      AnalyticAt ℂ F ((p,0),z) ∧ F ((p,0),z) = w ∧
      AnalyticAt ℂ K (p,y p) ∧ K (p,y p) = r4Coord (T p) 0 c e w j ∧
      AnalyticAt ℂ d (p,y p) ∧ d (p,y p) ≠ 0 ∧ AnalyticAt ℂ u (p,y p) ∧
      (∀ᶠ q in 𝓝 p, ∀ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h →
        h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) →
        ∀ V W R U, IsContactDualTranslation (S q) V R → IsContactDualTranslation (T q) W U →
        (∀ a b z i, r4Sees (S q) 0 a b z i → r4Coord (S q) 0 a b z i ∈ V i) →
        (∀ a b z i, r4Sees (T q) 0 a b z i → r4Coord (T q) 0 a b z i ∈ W i) →
        ∃ A : P81SourceComparison,
          A.IsContactAffine (r4Alpha (S q) i) (r4Alpha (T q) j) ∧ y q ∈ A.ray.source ∧
          (∃ (i' : ι) (j' : κ) (P B Q : P81SourceComparison),
            IsCalibratedChartTransition (S q) V R i i' P ∧
            IsProp81ChartComparison (S q) (T q) V R W U h i' j' B ∧
            IsCalibratedChartTransition (T q) W U j j' Q ∧
            A = (P.comp B).comp Q.inverse) ∧
          (∀ᶠ r in 𝓝 (y q), A.ray r = K (q,r) ∧ A.unit r = d (q,r) ∧ A.shift r = u (q,r)) ∧
          (∀ᶠ v : MPt × R4Z in 𝓝 (0,z),
            A.ray (r4Coord (S q) v.1 a b v.2 i) =
              r4Coord (T q) (f (q,v.1)) c e (F ((q,v.1),v.2)) j)) ∧
      ∀ r₀ : ℂ, r₀ ^ 2 = d (p,y p) →
        ∃ r : GenerationParam k × R4Y → ℂ, AnalyticAt ℂ r (p,y p) ∧ r (p,y p) = r₀ ∧
          (∀ᶠ z in 𝓝 (p,y p), r z ≠ 0 ∧ r z ^ 2 = d z) ∧
          ∀ s : GenerationParam k × R4Y → ℂ, ContinuousAt s (p,y p) → s (p,y p) = r₀ →
            (∀ᶠ z in 𝓝 (p,y p), s z ^ 2 = d z) → s =ᶠ[𝓝 (p,y p)] r

end ProjectiveTwistorEinsteinGerms.Cards
