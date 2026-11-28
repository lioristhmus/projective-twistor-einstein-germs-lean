module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Jet Calculus, Parametric Antiderivative, and Flat `ε = 0` Geometry (Section 5, v1)

Bundles all 38 downstream-used theorems of `FT14StepJetCalculus`:
1. `jetTrunc` algebra, inverse, congruence, and coefficient equivalence (16 clauses),
2. parametric derivative, ball constancy, multivariate composition, and holomorphic antiderivative (12 clauses),
3. flat `ε = 0` geometry of canonical readouts (10 clauses).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter
open scoped Topology BigOperators

def T_5_ft14_step_jet_calculus_v1 : Prop :=
  -- Block 1: `jetTrunc` algebra & congruence (16 clauses)
  ((∀ (M : ℕ) (a : JetAlgebra M), jetLift M a 0 = residue M a) ∧
   (∀ (M : ℕ) {f g : ℂ → ℂ}, f =ᶠ[𝓝 (0 : ℂ)] g → jetTrunc M f = jetTrunc M g) ∧
   (∀ (M : ℕ) (c : ℂ), jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c) ∧
   (∀ (M : ℕ), jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0) ∧
   (∀ (M : ℕ), jetTrunc M (fun _ : ℂ => (1 : ℂ)) = 1) ∧
   (∀ (M : ℕ) {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
     jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g) ∧
   (∀ (M : ℕ) {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
     jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g) ∧
   (∀ (M : ℕ) {f : ℂ → ℂ}, AnalyticAt ℂ f 0 →
     jetTrunc M (fun ε => -f ε) = -jetTrunc M f) ∧
   (∀ (M : ℕ) {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
     jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g) ∧
   (∀ (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ),
     (∀ a ∈ s, AnalyticAt ℂ (f a) 0) →
     jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a)) ∧
   (∀ (M : ℕ) {f : ℂ → ℂ}, AnalyticAt ℂ f 0 → f 0 ≠ 0 →
     jetTrunc M (fun ε => (f ε)⁻¹) * jetTrunc M f = 1 ∧
     jetTrunc M f * jetTrunc M (fun ε => (f ε)⁻¹) = 1) ∧
   (∀ (M : ℕ) {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → f 0 ≠ 0 →
     jetTrunc M f = jetTrunc M g →
     jetTrunc M (fun ε => (f ε)⁻¹) = jetTrunc M (fun ε => (g ε)⁻¹)) ∧
   (∀ (M : ℕ) {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → g 0 ≠ 0 →
     jetTrunc M (fun ε => f ε / g ε) = jetTrunc M f * jetTrunc M (fun ε => (g ε)⁻¹)) ∧
   (∀ (M : ℕ) (f g : ℂ → ℂ),
     jetTrunc M f = jetTrunc M g ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = ampTaylorCoeff g k) ∧
   (∀ (M : ℕ) (f : ℂ → ℂ),
     jetTrunc M f = 0 ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = 0) ∧
   (∀ (m : ℕ) {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
     f 0 = 0 → jetTrunc m g = 0 →
     jetTrunc (m + 1) (fun ε => f ε * g ε) = 0)) ∧
  -- Block 2: Derivatives, composition, polynomial sum, and parametric antiderivative (12 clauses)
  ((∀ {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ},
     (∀ a : ι, HasDerivAt (fun s => f s a) (f' a) t) → HasDerivAt f f' t) ∧
   (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ} {p₀ : E × ℂ},
     AnalyticAt ℂ F p₀ → AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀) ∧
   (∀ {F : ℂ × ℂ → ℂ} {t₀ : ℂ}, AnalyticAt ℂ F (0, t₀) → ∀ k : ℕ,
     AnalyticAt ℂ (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) t₀ ∧
     deriv (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) t₀ =
       ampTaylorCoeff (fun ε => deriv (fun t => F (ε, t)) t₀) k) ∧
   (∀ (M : ℕ) {F G : ℂ × ℂ → ℂ} {t₀ : ℂ},
     AnalyticAt ℂ F (0, t₀) → AnalyticAt ℂ G (0, t₀) →
     (∀ᶠ t in 𝓝 t₀, jetTrunc M (fun ε => F (ε, t)) = jetTrunc M (fun ε => G (ε, t))) →
     jetTrunc M (fun ε => deriv (fun t => F (ε, t)) t₀) =
       jetTrunc M (fun ε => deriv (fun t => G (ε, t)) t₀)) ∧
   (∀ {c : ℂ} {ρ : ℝ}, 0 < ρ → ∀ {f : ℂ → ℂ},
     (∀ t ∈ ball c ρ, DifferentiableAt ℂ f t) → (∀ t ∈ ball c ρ, deriv f t = 0) →
     ∀ t ∈ ball c ρ, f t = f c) ∧
   (∀ (M : ℕ) {ρ : ℝ}, 0 < ρ → ∀ {F : ℂ × ℂ → ℂ},
     (∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ F (0, t)) →
     jetTrunc M (fun ε => F (ε, 0)) = 0 →
     (∀ t ∈ ball (0 : ℂ) ρ, jetTrunc M (fun ε => deriv (fun s => F (ε, s)) t) = 0) →
     ∀ t ∈ ball (0 : ℂ) ρ, jetTrunc M (fun ε => F (ε, t)) = 0) ∧
   (∀ {ι : Type} [Fintype ι] (M : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (y₀ : ι → ℂ),
     AnalyticAt ℂ H (0, y₀) →
     (∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => H (ε, y)) = 0) →
     ∀ w : ι → ℂ, ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => fderiv ℂ H (ε, y) (0, w)) = 0) ∧
   (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ),
     AnalyticAt ℂ H (0, Y 0) →
     (∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0) →
     (∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => H (ε, y)) = 0) →
     jetTrunc M (fun ε => H (ε, Y ε)) = 0) ∧
   (∀ (M : ℕ) (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ),
     AnalyticAt ℂ H (0, τ 0) → AnalyticAt ℂ τ 0 →
     (∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => H (ε, t)) = 0) →
     jetTrunc M (fun ε => H (ε, τ ε)) = 0) ∧
   (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (Y₁ Y₂ : ℂ → ι → ℂ),
     AnalyticAt ℂ H (0, Y₁ 0) →
     (∀ a : ι, AnalyticAt ℂ (fun ε => Y₁ ε a) 0) →
     (∀ a : ι, AnalyticAt ℂ (fun ε => Y₂ ε a) 0) →
     (∀ᶠ y in 𝓝 (Y₁ 0), H (0, y) = H (0, Y₁ 0)) →
     jetTruncVec k Y₁ = jetTruncVec k Y₂ →
     jetTrunc (k + 1) (fun ε => H (ε, Y₁ ε)) = jetTrunc (k + 1) (fun ε => H (ε, Y₂ ε))) ∧
   (∀ (M : ℕ) (f : ℂ → ℂ),
     jetTrunc M (fun ε => ∑ k ∈ Finset.range (M + 1), ampTaylorCoeff f k * ε ^ k) = jetTrunc M f) ∧
   (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ProperSpace E]
     {U : Set E}, IsOpen U → ∀ {ρ : ℝ}, 0 < ρ →
     ∀ {f : E → ℂ → ℂ} {f0 : E → ℂ} {h : E × ℂ → ℂ},
     AnalyticOnNhd ℂ f0 U → AnalyticOnNhd ℂ h (U ×ˢ ball (0 : ℂ) ρ) →
     (∀ z ∈ U, f z 0 = f0 z) →
     (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (f z) (h (z, t)) t) →
     AnalyticOnNhd ℂ (fun p : E × ℂ => f p.1 p.2) (U ×ˢ ball (0 : ℂ) ρ))) ∧
  -- Block 3: Flat `ε = 0` geometry of canonical readouts (10 clauses)
  ((∀ (f : ℂ → MPt → K5Dir → ℂ) (ε : ℂ) (x : MPt) (a b : Index),
     trialMetricOfGraph f ε x a b = trialMetricOfGraph f ε x b a) ∧
   (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r : ℝ},
     IsGenerationPresentation P → IsFiniteContactStage C →
     (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
       C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q) →
     1 < r → FT4OverlapInAnnulus C r →
     (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
     ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z) ∧
   (∀ (i : K5Chart) (z : P9Pt),
     metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0) ∧
   (∀ (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j →
     ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z) ∧
   (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
     (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
     FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
     FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
     ∀ {x : MPt}, x ∈ ball (0 : MPt) r_pt → R.lift.auxMetric 0 x = FixedTangent.metric) ∧
   (∀ {M : ℕ} {C : GenerationStage M} {r_pt r_dir ρ₀ : ℝ},
     FT14LightStageChartFit C r_pt r_dir ρ₀ → ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i →
     ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ → ft2RayPoint i z t ∈ ball (0 : MPt) r_pt) ∧
   (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
     (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
     FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
     FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
     ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i → ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ →
     R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧ R.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt) ∧
   (∀ {g g' : MetricField} {x : MPt}, g =ᶠ[𝓝 x] g' → ∀ b c : Index,
     generationRicci g x b c = generationRicci g' x b c) ∧
   (∀ (x : MPt) (b c : Index), generationRicci (fun _ => FixedTangent.metric) x b c = 0) ∧
   (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
     (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
     FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
     FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
     ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i → ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ →
     R.lift.fundamental 0 i t z = !![1, t; 0, 1]))

end ProjectiveTwistorEinsteinGerms.Cards

end
