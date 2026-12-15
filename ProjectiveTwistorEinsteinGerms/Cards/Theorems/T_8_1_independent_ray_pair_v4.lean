module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



/-- Proposition 8.1 over a parameter germ of independent ray data.
Recover both metrics first, with no generated representative in the input.
Matching records give a single marked base, the actual ray comparison,
all three joint contact-affine coordinates, their inverse and the initialized
analytic square root. Only the contact forms on the incidence are needed. -/
def T_8_1_independent_ray_pair_v4 : Prop :=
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
    (∀ᶠ q in 𝓝 p, ∀ g g', RayRecoversT (S q) g → RayRecoversT (T q) g' →
      germPlusRecord (L q) g = germPlusRecord (L q) g' ∧
      germMinusRecord (L q) g = germMinusRecord (L q) g') →
    ∃ (g g' : GenerationParam k → MetricField) (f : R4Base k → MPt),
      AnalyticAt ℂ f (p,0) ∧
      (∀ i j, AnalyticAt ℂ (fun t : R4Base k => g t.1 t.2 i j) (p,0) ∧
        AnalyticAt ℂ (fun t : R4Base k => g' t.1 t.2 i j) (p,0)) ∧
      (∀ᶠ q in 𝓝 p,
        RayRecoversT (S q) (g q) ∧ RayRecoversT (T q) (g' q) ∧
        IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (g' q) ∧
        ∃ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h ∧
          h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x))) ∧
    ∀ a b z i, r4Sees (S p) 0 a b z i →
    let y := fun q => r4Coord (S q) 0 a b z i
    ∃ (c e : Bool) (w : R4Z) (j : κ) (F : R4Base k × R4Z → R4Z)
      (K : GenerationParam k × R4Y → R4Y) (d u : GenerationParam k × R4Y → ℂ),
      r4Sees (T p) 0 c e w j ∧
      AnalyticAt ℂ F ((p,0),z) ∧ F ((p,0),z) = w ∧
      AnalyticAt ℂ K (p,y p) ∧ K (p,y p) = r4Coord (T p) 0 c e w j ∧
      AnalyticAt ℂ d (p,y p) ∧ d (p,y p) ≠ 0 ∧ AnalyticAt ℂ u (p,y p) ∧
      (∃ K' : GenerationParam k × R4Y → R4Y,
        let M := fun x : GenerationParam k × R4Y => (x.1,K x)
        let N := fun x : GenerationParam k × R4Y => (x.1,K' x)
        let o := (p,y p)
        AnalyticAt ℂ N (M o) ∧
        AnalyticAt ℂ (d ∘ N) (M o) ∧ AnalyticAt ℂ (u ∘ N) (M o) ∧
        (∀ᶠ x in 𝓝 o, N (M x) = x ∧ d x ≠ 0 ∧
          ∀ t : ℂ, d (N (M x)) * ((d x)⁻¹ * t + u x - u (N (M x))) = t) ∧
        (∀ᶠ x in 𝓝 (M o), M (N x) = x ∧ d (N x) ≠ 0 ∧
          ∀ t : ℂ, (d (N x))⁻¹ * (d (N x) * (t - u (N x))) + u (N x) = t)) ∧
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
