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


/-- Theorem 2.4, Proposition 8.1 and D.8. Keep the recovered input,
the Cartan comparison, the traced normalization and the rooted windows.
The marked ray maps in both directions are unique as germs. Their base
maps factor with the actual normalization into the physical isometries.
On every common open restriction with joint contact forms, the normalized
tuple is the centre of a finite system of comparisons. Index none denotes
the original family. The transitions are holomorphic on the moving images
and agree with the fibrewise calibrated composites throughout every
preconnected common source through the hit, including off the central sky. -/
def T_2_4_actual_ray_components_v5 : Prop :=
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
            ∀ u ∈ s, δ < r u ∧ patch a b u.val (r u)) ∧
        (∀ q ∈ B.nearby,
          let W := req.W
          let c := RayHom.base (B.comparison q 1)
          ∃ m : MetricField,
            RayRecoversT (T q) m ∧ IsMarkedEinsteinGerm (L q) m ∧
            germPlusRecord (L q) m = germPlusRecord (L q) (g q) ∧
            germMinusRecord (L q) m = germMinusRecord (L q) (g q) ∧
            IsFixedMarkIsometryVia c m (W.metric q 1) ∧
            (∃ (h : RayHom K5Chart ι) (j : RayHom ι K5Chart),
              IsRayComparisonT (T q) (S q) h ∧ IsRayComparisonT (S q) (T q) j ∧
              IsFixedMarkIsometryVia (RayHom.base h) m (g q) ∧
              IsFixedMarkIsometryVia (RayHom.base j) (g q) m) ∧
            ∀ {ν : Type} [Fintype ν] (D : RayTuple ν) (d : MetricField),
              IsRayObjectT (L q) D → RayRecoversT D d →
              germPlusRecord (L q) d = germPlusRecord (L q) (g q) →
              germMinusRecord (L q) d = germMinusRecord (L q) (g q) →
              (∃ h : RayHom K5Chart ν, IsRayComparisonT (T q) D h) ∧
              (∃ j : RayHom ν K5Chart, IsRayComparisonT D (T q) j) ∧
              ∀ (h : RayHom K5Chart ν) (j : RayHom ν K5Chart),
                IsRayComparisonT (T q) D h → IsRayComparisonT D (T q) j →
                (∀ h', IsRayComparisonT (T q) D h' → RayComparisonGermEqT (T q) D h h') ∧
                (∀ j', IsRayComparisonT D (T q) j' → RayComparisonGermEqT D (T q) j j') ∧
                IsFixedMarkIsometryVia (RayHom.base h) m d ∧
                IsFixedMarkIsometryVia (RayHom.base j) d m ∧
                (RayHom.base j ∘ RayHom.base h) =ᶠ[𝓝 (0 : MPt)] id ∧
                (RayHom.base h ∘ RayHom.base j) =ᶠ[𝓝 (0 : MPt)] id ∧
                (∀ f, IsFixedMarkIsometryVia f d (W.metric q 1) →
                  (c ∘ RayHom.base j) =ᶠ[𝓝 (0 : MPt)] f) ∧
                (∀ r, IsFixedMarkIsometryVia r (W.metric q 1) d →
                  (r ∘ c) =ᶠ[𝓝 (0 : MPt)] RayHom.base h)) ∧
        ∀ {A : Type} [Fintype A] {κ : A → Type} [∀ e, Fintype (κ e)]
          (U₀ : Set (GenerationParam k)) (E : ∀ e, GenerationParam k → RayTuple (κ e)),
          IsOpen U₀ → U₀ ⊆ B.nearby →
          (∀ e, IsIndependentRayFamilyV4 U₀ L (E e)) →
          (∀ e, ∀ q ∈ U₀, ∃ d, RayRecoversT (E e q) d ∧
            germPlusRecord (L q) d = germPlusRecord (L q) (g q) ∧
            germMinusRecord (L q) d = germMinusRecord (L q) (g q)) →
          (∀ p ∈ U₀, ∀ a b z i, r4Sees (S p) 0 a b z i →
            AnalyticAt ℂ (fun w : R4Base k × R4Z =>
              r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
          (∀ e, ∀ p ∈ U₀, ∀ a b z i, r4Sees (E e p) 0 a b z i →
            AnalyticAt ℂ (fun w : R4Base k × R4Z =>
              r4Alpha (E e w.1.1) i (r4Chart (E e) a b i w)) ((p,0),z)) →
          let idx : Option A → Type := fun t => t.elim ι κ
          let targets : ∀ t, GenerationParam k → RayTuple (idx t) :=
            Option.rec (motive := fun t => GenerationParam k → RayTuple (idx t)) S E
          let patch := fun (a b : Bool) (o : GenerationParam k × R4Z) (r : ℝ) =>
            let p := o.1
            let z := o.2
            ∃ (ρ : ℝ) (i : K5Chart) (c b' : (Option A) → Bool) (j : ∀ e, idx e)
              (f : (Option A) → R4Base k → MPt) (F : (Option A) → R4Base k × R4Z → R4Z)
              (K K' : (Option A) → GenerationParam k × R4Y → R4Y)
              (d u : (Option A) → GenerationParam k × R4Y → ℂ),
            let y := fun q => r4Coord (T q) 0 a b z i
            let l := (p,y p)
            let M := fun e (x : GenerationParam k × R4Y) => (x.1,K e x)
            let N := fun e (x : GenerationParam k × R4Y) => (x.1,K' e x)
            let D := ball l ρ
            let E := fun e => M e '' D
            let G := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
              (M e v.1,((d e v.1)⁻¹ * v.2.1 + u e v.1 * v.2.2,v.2.2))
            let H := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
              (N e v.1,(d e (N e v.1) * (v.2.1 - u e (N e v.1) * v.2.2),v.2.2))
            let C := fun e t => G t ∘ H e
            let B := fun e t => M t ∘ N e
            let m := fun e t x => d t (N e x) * (d e (N e x))⁻¹
            let s := fun e t x => u t (N e x) - (d t (N e x))⁻¹ * d e (N e x) * u e (N e x)
            r < ρ ∧ r4Sees (T p) 0 a b z i ∧
            (∀ e, IsOpen (E e) ∧ M e l ∈ E e ∧ AnalyticOnNhd ℂ (f e) (ball (p,0) r) ∧
              (∀ x ∈ D, AnalyticAt ℂ (M e) x ∧ AnalyticAt ℂ (d e) x ∧
                AnalyticAt ℂ (u e) x ∧ r < ‖d e x‖ ∧ N e (M e x) = x ∧
                ∀ v, AnalyticAt ℂ (G e) (x,v) ∧ H e (G e (x,v)) = (x,v)) ∧
              ∀ x ∈ E e, AnalyticAt ℂ (N e) x ∧ N e x ∈ D ∧ M e (N e x) = x ∧
                ∀ v, AnalyticAt ℂ (H e) (x,v) ∧ G e (H e (x,v)) = (x,v)) ∧
            (∀ e t g, ∀ x ∈ E e, B e t x ∈ E t ∧ AnalyticAt ℂ (B e t) x ∧
              AnalyticAt ℂ (m e t) x ∧ AnalyticAt ℂ (s e t) x ∧ m e t x ≠ 0 ∧
              B t g (B e t x) = B e g x ∧
              m e g x = m t g (B e t x) * m e t x ∧
              s e g x = (m t g (B e t x))⁻¹ * s e t x + s t g (B e t x) ∧
              ∀ v, AnalyticAt ℂ (C e t) (x,v) ∧
                C e t (x,v) = (B e t x,((m e t x)⁻¹ * v.1 + s e t x * v.2,v.2)) ∧
                C e e (x,v) = (x,v) ∧ C t e (C e t (x,v)) = (x,v) ∧
                C t g (C e t (x,v)) = C e g (x,v)) ∧
            (∀ v ∈ ball ((p,(0 : MPt)),z) r,
              let x := (v.1.1,r4Chart T a b i v)
              r4Sees (T v.1.1) v.1.2 a b v.2 i ∧ x ∈ D ∧
              ∀ e, r4Sees (targets e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e) ∧
                AnalyticAt ℂ (F e) v ∧
                K e x = r4Coord (targets e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e)) ∧
            ∀ q ∈ ball p r, q ∈ U₀ ∧ (q,y q) ∈ D ∧
              ∃ V R, ∃ (W : ∀ e, idx e → Set R4Y) (U : ∀ e, idx e → R4Y → R4V)
                (h : ∀ e, RayHom K5Chart (idx e)) (P : (Option A) → P81SourceComparison),
                IsContactDualTranslation (T q) V R ∧
                (∀ e, IsRayComparisonT (T q) (targets e q) (h e) ∧
                  (h e).1 =ᶠ[𝓝 (0 : MPt)] (fun x => f e (q,x)) ∧
                  IsContactDualTranslation (targets e q) (W e) (U e) ∧
                  (P e).IsContactAffine (r4Alpha (T q) i) (r4Alpha (targets e q) (j e)) ∧
                  ∃ i' j' X Y Z, IsCalibratedChartTransition (T q) V R i i' X ∧
                    IsProp81ChartComparison (T q) (targets e q) V R (W e) (U e) (h e) i' j' Y ∧
                    IsCalibratedChartTransition (targets e q) (W e) (U e) (j e) j' Z ∧
                    P e = (X.comp Y).comp Z.inverse) ∧
                (∀ᶠ w in 𝓝 (y q), (q,w) ∈ D ∧
                  ∀ e, w ∈ (P e).ray.source ∧ (P e).ray w = K e (q,w) ∧
                    (P e).unit w = d e (q,w) ∧ (P e).shift w = u e (q,w) ∧
                    ∀ t, let A' := (P e).inverse.comp (P t)
                         let x := M e (q,w)
                         x.2 ∈ A'.ray.source ∧ A'.ray x.2 = (B e t x).2 ∧
                         A'.unit x.2 = m e t x ∧ A'.shift x.2 = s e t x) ∧
                ∀ X : Set R4Y, IsPreconnected X → y q ∈ X → (∀ w ∈ X, (q,w) ∈ D) →
                  ∀ e t, X ⊆ (P e).ray.source → X ⊆ (P t).ray.source → ∀ w ∈ X,
                    let A' := (P e).inverse.comp (P t)
                    let x := M e (q,w)
                    (P e).ray w = K e (q,w) ∧ (P e).unit w = d e (q,w) ∧
                    (P e).shift w = u e (q,w) ∧
                    x ∈ E e ∧ x.2 ∈ A'.ray.source ∧ A'.ray x.2 = (B e t x).2 ∧
                    A'.unit x.2 = m e t x ∧ A'.shift x.2 = s e t x ∧
                    ∀ h : ℂ, A'.affine (x.2,h) =
                      ((B e t x).2, (m e t x)⁻¹ * h + s e t x)
          ∀ (P : Set (GenerationParam k)) (Z : Set R4Z), IsCompact P → P ⊆ U₀ → IsCompact Z →
            let C := P ×ˢ Z
            ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
              (∀ x ∈ C, ∃ v ∈ s, ball x δ ⊆ ball v.val (r v)) ∧
              ∀ v ∈ s, δ < r v ∧ patch a b v.val (r v)

end ProjectiveTwistorEinsteinGerms.Cards
end
