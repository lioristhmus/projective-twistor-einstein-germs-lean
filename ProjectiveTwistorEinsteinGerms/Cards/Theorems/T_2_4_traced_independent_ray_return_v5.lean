module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology


/-- The independent family and its very own generated return. The same
input supplies both physical and normalized comparisons. Every analytic
request for the fixed traced source is permitted. The normalized tuple
itself has joint incidence and chosen forms. Given joint forms on the
original side, comparison with that tuple has a finite cover of the full
retained product, including reciprocal affine maps and both root charts. -/
def T_2_4_traced_independent_ray_return_v5 : Prop :=
  ∀ (P : GenerationPresentation) (src : TracedRootedClockSkySource P),
  ∀ {k : ℕ} {ι : Type} [Fintype ι] {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι), IsIndependentRayFamilyV4 Ω L S →
    ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
    ∃ (a : GenerationInput k) (g : GenerationParam k → MetricField) (r C R : ℝ) (ha : IsGenerationInput a),
      IsBoundedGenerationInput a ∧ a.retained = K ∧ a.label = L ∧
      closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < r ∧ 0 < C ∧ 0 < R ∧
      (∀ i j, AnalyticOnNhd ℂ (fun t : R4Base k => g t.1 t.2 i j)
        (a.base ×ˢ ball (0 : MPt) r)) ∧
      (∀ p ∈ a.base, ∀ x ∈ ball (0 : MPt) r,
        (g p x).det ≠ 0 ∧ ∀ i j, g p x i j = g p x j i) ∧
      (∀ p ∈ a.base, IsMarkedEinsteinGerm (L p) (g p) ∧ RayRecoversT (S p) (g p) ∧
        (∀ f, RayRecoversT (S p) f → g p =ᶠ[𝓝 (0 : MPt)] f) ∧
        generationPlus (a.input p) = germPlusRecord (L p) (g p) ∧
        generationMinus (a.input p) = germMinusRecord (L p) (g p) ∧
        ∀ n, residueEvNormPlus n (generationPlus (a.input p) n) ≤
          C * (n.factorial : ℝ) * (R ^ n)⁻¹ ∧
          residueEvNormMinus n (generationMinus (a.input p) n) ≤
          C * (n.factorial : ℝ) * (R ^ n)⁻¹) ∧
      (∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n (germPlusRecord (L p) (g p) n) b j) a.base ∧
        AnalyticOnNhd ℂ (fun p => residueMinusComp n (germMinusRecord (L p) (g p) n) b j) a.base) ∧
      (∀ P : GenerationPresentation,
        (∃ B : CartanGenerationWitness k, IsCartanGenerationWitness P a B) ∧
        ∀ B : CartanGenerationWitness k, IsCartanGenerationWitness P a B →
        ∀ p ∈ a.base, ∃ f r : R4Base k → MPt,
          AnalyticAt ℂ f (p,0) ∧ AnalyticAt ℂ r (p,0) ∧
          (∀ᶠ t : R4Base k in 𝓝 (p,0), f (t.1,r t) = t.2 ∧ r (t.1,f t) = t.2) ∧
          ∀ᶠ q in 𝓝 p,
            q ∈ a.base ∧ IsRayObjectT (L q) (B.ray q 1) ∧
            RayRecoversT (B.ray q 1) (B.metric q 1) ∧
            germPlusRecord (L q) (B.metric q 1) = generationPlus (a.input q) ∧
            germMinusRecord (L q) (B.metric q 1) = generationMinus (a.input q) ∧
            IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (B.metric q 1) ∧
            IsFixedMarkIsometryVia (fun x => r (q,x)) (B.metric q 1) (g q) ∧
            ∃ (h : RayHom ι K5Chart) (j : RayHom K5Chart ι),
              IsRayComparisonT (S q) (B.ray q 1) h ∧
              IsRayComparisonT (B.ray q 1) (S q) j ∧
              RayHom.base h =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
              RayHom.base j =ᶠ[𝓝 (0 : MPt)] (fun x => r (q,x))) ∧
      Nonempty (SameSourceAnalyticRequest P a) ∧
      ∀ req : SameSourceAnalyticRequest P a,
        let B := (tracedRootedSourceSelection src).analytic a ha req
        let T := fun p => B.ray p 1
        K ⊆ B.nearby ∧ B.nearby ⊆ a.base ∧
        IsIndependentRayFamilyV4 B.nearby L T ∧
        (∀ p ∈ B.nearby, ∀ b c z i, r4Sees (T p) 0 b c z i →
          AnalyticAt ℂ (fun w : R4Base k × R4Z =>
            r4Alpha (T w.1.1) i (r4Chart T b c i w)) ((p,0),z)) ∧
        (∀ q ∈ B.nearby, IsGeneratedRayAtOne a req.W B q ∧
          ∃ g', RayRecoversT (S q) (g q) ∧ RayRecoversT (T q) g' ∧
            germPlusRecord (L q) (g q) = germPlusRecord (L q) g' ∧
            germMinusRecord (L q) (g q) = germMinusRecord (L q) g') ∧
        ((∀ p ∈ B.nearby, ∀ b c z i, r4Sees (S p) 0 b c z i →
          AnalyticAt ℂ (fun w : R4Base k × R4Z =>
            r4Alpha (S w.1.1) i (r4Chart S b c i w)) ((p,0),z)) →
        let patch := fun (a b : Bool) (o : GenerationParam k × R4Z) (r : ℝ) =>
          let p := o.1
          let z := o.2
          ∃ (ρ : ℝ) (i : ι) (c e : Bool) (w : R4Z) (j : K5Chart)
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
            (∀ q ∈ ball p r, q ∈ B.nearby ∧ RayRecoversT (S q) (g q) ∧ RayRecoversT (T q) (g' q) ∧
              IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (g' q) ∧
              ∃ h : RayHom ι K5Chart, ∃ V W R U, IsRayComparisonT (S q) (T q) h ∧
                h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
                IsContactDualTranslation (S q) V R ∧ IsContactDualTranslation (T q) W U ∧
                (∀ a b z i, r4Sees (S q) 0 a b z i → r4Coord (S q) 0 a b z i ∈ V i) ∧
                (∀ a b z i, r4Sees (T q) 0 a b z i → r4Coord (T q) 0 a b z i ∈ W i) ∧
                ∃ A : P81SourceComparison,
                  A.IsContactAffine (r4Alpha (S q) i) (r4Alpha (T q) j) ∧ y q ∈ A.ray.source ∧
                  (∃ (i' : ι) (j' : K5Chart) (P B Q : P81SourceComparison),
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
        ∀ Z : Set R4Z, IsCompact Z →
          let C := K ×ˢ Z
          ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
            (∀ x ∈ C, ∃ u ∈ s, ball x δ ⊆ ball u.val (r u)) ∧
            ∀ u ∈ s, δ < r u ∧ patch a b u.val (r u))

end ProjectiveTwistorEinsteinGerms.Cards
end
