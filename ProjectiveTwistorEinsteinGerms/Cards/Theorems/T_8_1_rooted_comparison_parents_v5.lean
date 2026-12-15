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



/-- Actual calibrated affine comparison on common open parents over
the full compact set in every angular chart. The trace is the joint
comparison in the original contact coordinates, including the moving
point variable, and both inverse identities hold on open balls. Each initial square
root extends on the very same forward parent, and the reciprocal over
the inverse is holomorphic on the backward parent. -/
def T_8_1_rooted_comparison_parents_v5 : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι) (T : GenerationParam k → RayTuple κ),
    IsIndependentRayFamilyV4 Ω L S → IsIndependentRayFamilyV4 Ω L T →
    (∀ p ∈ Ω, ∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
    (∀ p ∈ Ω, ∀ a b z i, r4Sees (T p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (T w.1.1) i (r4Chart T a b i w)) ((p,0),z)) →
    (∀ q ∈ Ω, (∃ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h) ∨
      ∃ g g', RayRecoversT (S q) g ∧ RayRecoversT (T q) g' ∧
      germPlusRecord (L q) g = germPlusRecord (L q) g' ∧
      germMinusRecord (L q) g = germMinusRecord (L q) g') →
    let patch := fun (a b : Bool) (o : GenerationParam k × R4Z) (r : ℝ) =>
      let p := o.1
      let z := o.2
      ∃ (ρ : ℝ) (i : ι) (c e : Bool) (w : R4Z) (j : κ)
        (g g' : GenerationParam k → MetricField) (f : R4Base k → MPt)
        (F : R4Base k × R4Z → R4Z) (K K' : GenerationParam k × R4Y → R4Y)
        (d u : GenerationParam k × R4Y → ℂ),
        let y := fun q => r4Coord (S q) 0 a b z i
        let M := fun x : GenerationParam k × R4Y => (x.1,K x)
        let N := fun x : GenerationParam k × R4Y => (x.1,K' x)
        let l := (p,y p)
        r < ρ ∧ r4Sees (S p) 0 a b z i ∧ r4Sees (T p) 0 c e w j ∧
        F ((p,0),z) = w ∧ K l = r4Coord (T p) 0 c e w j ∧
        AnalyticOnNhd ℂ f (ball (p,0) r) ∧
        (∀ m n, AnalyticOnNhd ℂ (fun t : R4Base k => g t.1 t.2 m n) (ball (p,0) r) ∧
          AnalyticOnNhd ℂ (fun t : R4Base k => g' t.1 t.2 m n) (ball (p,0) r)) ∧
        (∀ x ∈ ball l ρ, AnalyticAt ℂ K x ∧ AnalyticAt ℂ d x ∧ AnalyticAt ℂ u x ∧
          N (M x) = x ∧ r < ‖d x‖ ∧
          ∀ t : ℂ, d (N (M x)) * ((d x)⁻¹ * t + u x - u (N (M x))) = t) ∧
        (∀ x ∈ ball (M l) ρ, AnalyticAt ℂ N x ∧ AnalyticAt ℂ (d ∘ N) x ∧
          AnalyticAt ℂ (u ∘ N) x ∧ M (N x) = x ∧ d (N x) ≠ 0 ∧
          ∀ t : ℂ, (d (N x))⁻¹ * (d (N x) * (t - u (N x))) + u (N x) = t) ∧
        (∀ x ∈ ball l ρ, ∀ t : ℂ, AnalyticAt ℂ
          (fun y : (GenerationParam k × R4Y) × ℂ => (M y.1,(d y.1)⁻¹ * y.2 + u y.1)) (x,t)) ∧
        (∀ x ∈ ball (M l) ρ, ∀ t : ℂ, AnalyticAt ℂ
          (fun y : (GenerationParam k × R4Y) × ℂ =>
            (N y.1,d (N y.1) * (y.2 - u (N y.1)))) (x,t)) ∧
        (∀ z₀ : ℂ, z₀ ^ 2 = d l → ∃ s : GenerationParam k × R4Y → ℂ, s l = z₀ ∧
          (∀ x ∈ ball l ρ, AnalyticAt ℂ s x ∧ s x ≠ 0 ∧ s x ^ 2 = d x) ∧
          (∀ x ∈ ball (M l) ρ, AnalyticAt ℂ (fun y => (s (N y))⁻¹) x ∧
            s (N x) ≠ 0 ∧ (s (N x))⁻¹ ^ 2 = (d (N x))⁻¹) ∧
          ∀ r : GenerationParam k × R4Y → ℂ, ContinuousAt r l → r l = z₀ →
            (∀ᶠ x in 𝓝 l, r x ^ 2 = d x) → r =ᶠ[𝓝 l] s) ∧
        (∀ q ∈ ball p r, q ∈ Ω ∧ RayRecoversT (S q) (g q) ∧ RayRecoversT (T q) (g' q) ∧
          IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (g' q) ∧
          ∃ h : RayHom ι κ, ∃ V W R U, IsRayComparisonT (S q) (T q) h ∧
            h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
            IsContactDualTranslation (S q) V R ∧ IsContactDualTranslation (T q) W U ∧
            (∀ a b z i, r4Sees (S q) 0 a b z i → r4Coord (S q) 0 a b z i ∈ V i) ∧
            (∀ a b z i, r4Sees (T q) 0 a b z i → r4Coord (T q) 0 a b z i ∈ W i) ∧
            ∃ A : P81SourceComparison,
              A.IsContactAffine (r4Alpha (S q) i) (r4Alpha (T q) j) ∧ y q ∈ A.ray.source ∧
              (∃ (i' : ι) (j' : κ) (P B Q : P81SourceComparison),
                IsCalibratedChartTransition (S q) V R i i' P ∧
                IsProp81ChartComparison (S q) (T q) V R W U h i' j' B ∧
                IsCalibratedChartTransition (T q) W U j j' Q ∧
                A = (P.comp B).comp Q.inverse) ∧
              (∀ᶠ t in 𝓝 (y q), A.ray t = K (q,t) ∧ A.unit t = d (q,t) ∧ A.shift t = u (q,t))) ∧
        (∀ v ∈ ball ((p,(0 : MPt)),z) r,
          r4Sees (S v.1.1) v.1.2 a b v.2 i ∧
          r4Sees (T v.1.1) (f v.1) c e (F v) j ∧ AnalyticAt ℂ F v ∧
          (v.1.1,r4Chart S a b i v) ∈ ball l ρ ∧
          K (v.1.1,r4Chart S a b i v) =
            r4Coord (T v.1.1) (f v.1) c e (F v) j)
    ∀ (P : Set (GenerationParam k)) (Z : Set R4Z), IsCompact P → P ⊆ Ω → IsCompact Z →
      let C := P ×ˢ Z
      ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
        (∀ x ∈ C, ∃ u ∈ s, ball x δ ⊆ ball u.val (r u)) ∧
        ∀ u ∈ s, δ < r u ∧ patch a b u.val (r u)

end ProjectiveTwistorEinsteinGerms.Cards
end
