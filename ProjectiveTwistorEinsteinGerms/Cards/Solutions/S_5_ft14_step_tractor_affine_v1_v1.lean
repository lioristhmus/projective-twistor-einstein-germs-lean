module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_tractor_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_optical_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof of `T_5_ft14_step_tractor_affine_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter
open MultiParameterNativeJets
open scoped Topology BigOperators

private class TractorHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_1_flat_transition_analytic_at [TractorHyp T_5_1_flat_transition_analytic_at] : T_5_1_flat_transition_analytic_at := TractorHyp.out
private abbrev C_5_jet_coeff_basic [TractorHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := TractorHyp.out
private abbrev C_6_amp_coeff_spatial_deriv [TractorHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := TractorHyp.out
private abbrev C_6_jet_coeff_trunc_formula [TractorHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := TractorHyp.out
private abbrev C_6_jet_multivariate_comp_inner [TractorHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := TractorHyp.out
private abbrev C_6_jet_trunc_residue [TractorHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := TractorHyp.out
private theorem ft14_fundamental_evolution_of_schouten_zero [TractorHyp T_5_ft14_step_optical_ode_v1] : ∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (_ : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (_ : FT14LightStageDensityHyp C r_pt d)
    (_ : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (_ : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0)
    {i : K5Chart} {z : P9Pt} (_ : z ∈ C.chart i), ∀ t ∈ ball (0 : ℂ) ρ₀,
      AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, t) ∧
      sourceRayDensity R.lift 0 i z t ≠ 0 ∧
      jetTrunc (N + 1) (fun ε => (R.lift.fundamental ε i t z).det) = 1 ∧
      (∀ q : Fin 2, jetTrunc (N + 1) (fun ε => ((R.lift.fundamental ε i t z).mulVec
          (finiteSourceState R.lift ε i z)) q) =
        jetTrunc (N + 1) (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε i z) t q)) ∧
      jetTrunc (N + 1) (fun ε => deriv (sourceReadoutAffineOffset R ε i z) t) =
        jetTrunc (N + 1) (fun ε => (sourceRayDensity R.lift ε i z t)⁻¹ ^ 2) :=
  (TractorHyp.out (P := T_5_ft14_step_optical_ode_v1)).1
private theorem ft14_schouten_zero_of_einstein_ball [TractorHyp T_5_ft14_step_optical_ode_v1] : ∀ {N : ℕ}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (_ : FT14LightStageDensityHyp C r_pt d)
    (_ : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (_ : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R.lift.rawMetric ε) x b c) =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R.lift.rawMetric ε x b c)), ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0 :=
  (TractorHyp.out (P := T_5_ft14_step_optical_ode_v1)).2
private theorem ft14j_jetLift_zero [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (a : JetAlgebra M), jetLift M a 0 = residue M a :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.1
private theorem ft14j_jetTrunc_congr [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : f =ᶠ[𝓝 (0 : ℂ)] g), jetTrunc M f = jetTrunc M g :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.1
private theorem ft14j_jetTrunc_const [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (c : ℂ), jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.1
private theorem ft14j_jetTrunc_zero [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ), jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.1
private theorem ft14j_jetTrunc_one [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ), jetTrunc M (fun _ : ℂ => (1 : ℂ)) = 1 :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.1
private theorem ft14j_jetTrunc_add [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.1
private theorem ft14j_jetTrunc_mul [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_sub [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_sum [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (_ : ∀ a ∈ s, AnalyticAt ℂ (f a) 0), jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_inv_congr [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0) (_ : f 0 ≠ 0) (_ : jetTrunc M f = jetTrunc M g), jetTrunc M (fun ε => (f ε)⁻¹) = jetTrunc M (fun ε => (g ε)⁻¹) :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_div [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0) (_ : g 0 ≠ 0), jetTrunc M (fun ε => f ε / g ε) = jetTrunc M f * jetTrunc M (fun ε => (g ε)⁻¹) :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_eq_iff [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (f g : ℂ → ℂ), jetTrunc M f = jetTrunc M g ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = ampTaylorCoeff g k :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_eq_zero_iff [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (f : ℂ → ℂ), jetTrunc M f = 0 ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = 0 :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_hasDerivAt_pi [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (_ : ∀ a : ι, HasDerivAt (fun s => f s a) (f' a) t), HasDerivAt f f' t :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.1
private theorem ft14j_analyticAt_deriv_snd [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {p₀ : E × ℂ} (_ : AnalyticAt ℂ F p₀), AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀ :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.1
private theorem ft14j_ampTaylorCoeff_deriv_snd [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {F : ℂ × ℂ → ℂ} {t₀ : ℂ}
    (_ : AnalyticAt ℂ F (0, t₀)) (k : ℕ), AnalyticAt ℂ (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) t₀ ∧
    deriv (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) t₀ =
      ampTaylorCoeff (fun ε => deriv (fun t => F (ε, t)) t₀) k :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.1
private theorem ft14j_jetTrunc_comp_zero_scalar [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ)
    (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ)
    (_ : AnalyticAt ℂ H (0, τ 0)) (_ : AnalyticAt ℂ τ 0)
    (_ : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => H (ε, t)) = 0), jetTrunc M (fun ε => H (ε, τ ε)) = 0 :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_comp_succ_of_const_zero [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (Y₁ Y₂ : ℂ → ι → ℂ)
    (_ : AnalyticAt ℂ H (0, Y₁ 0))
    (_ : ∀ a : ι, AnalyticAt ℂ (fun ε => Y₁ ε a) 0)
    (_ : ∀ a : ι, AnalyticAt ℂ (fun ε => Y₂ ε a) 0)
    (_ : ∀ᶠ y in 𝓝 (Y₁ 0), H (0, y) = H (0, Y₁ 0))
    (_ : jetTruncVec k Y₁ = jetTruncVec k Y₂), jetTrunc (k + 1) (fun ε => H (ε, Y₁ ε)) = jetTrunc (k + 1) (fun ε => H (ε, Y₂ ε)) :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_polySum [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (f : ℂ → ℂ), jetTrunc M (fun ε => ∑ k ∈ Finset.range (M + 1), ampTaylorCoeff f k * ε ^ k) = jetTrunc M f :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_antideriv_holo [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ProperSpace E] {U : Set E} (_ : IsOpen U) {ρ : ℝ} (_ : 0 < ρ)
    {f : E → ℂ → ℂ} {f0 : E → ℂ} {h : E × ℂ → ℂ}
    (_ : AnalyticOnNhd ℂ f0 U)
    (_ : AnalyticOnNhd ℂ h (U ×ˢ ball (0 : ℂ) ρ))
    (_ : ∀ z ∈ U, f z 0 = f0 z)
    (_ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (f z) (h (z, t)) t), AnalyticOnNhd ℂ (fun p : E × ℂ => f p.1 p.2) (U ×ˢ ball (0 : ℂ) ρ) :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.2.2.2.2.2.2
private theorem ft14_trialMetricOfGraph_symm [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ (f : ℂ → MPt → K5Dir → ℂ) (ε : ℂ) (x : MPt)
    (a b : Index), trialMetricOfGraph f ε x a b = trialMetricOfGraph f ε x b a :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.1
private theorem ft14_stage_point_residue [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r : ℝ} (_ : IsGenerationPresentation P)
    (_ : IsFiniteContactStage C)
    (_ : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (_ : 1 < r) (_ : FT4OverlapInAnnulus C r), (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.1
private theorem ft14_auxMetric_zero_eq_flat [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (_ : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (_ : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {x : MPt} (_ : x ∈ ball (0 : MPt) r_pt), R.lift.auxMetric 0 x = FixedTangent.metric :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.1
private theorem ft14_flat_ray_in_ball [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {M : ℕ} {C : GenerationStage M} {r_pt r_dir ρ₀ : ℝ}
    (_ : FT14LightStageChartFit C r_pt r_dir ρ₀) {i : K5Chart} {z : P9Pt} (_ : z ∈ C.chart i)
    {t : ℂ} (_ : t ∈ ball (0 : ℂ) ρ₀), ft2RayPoint i z t ∈ ball (0 : MPt) r_pt :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.2.1
private theorem ft14_flat_ray_eq [TractorHyp T_5_ft14_step_jet_calculus_v1] : ∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (_ : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (_ : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (_ : z ∈ C.chart i) {t : ℂ} (_ : t ∈ ball (0 : ℂ) ρ₀), R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧ R.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt :=
  (TractorHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.2.2.1

private theorem ft14ta_hitTime_flat_analytic [TractorHyp T_5_1_flat_transition_analytic_at] (i j : K5Chart) {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    AnalyticAt ℂ (fun w : P9Pt => ft2HitTime i j w) z := by
  have hop : IsOpen (k5Overlap i j) := by
    have part (p : Prop) (v : Fin 5) : IsOpen {w : P9Pt | p → w v ≠ 0} := by
      by_cases h : p
      · simpa only [h, true_implies] using
          (isOpen_ne_fun (continuous_apply v) continuous_const : IsOpen {w : P9Pt | w v ≠ 0})
      · simp [h]
    exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)
  have htr : AnalyticAt ℂ (k5Transition i j) z :=
    C_5_1_flat_transition_analytic_at i j hop subset_rfl z hz
  have hcoord : ∀ {a b c d : P9Pt → ℂ} {w : P9Pt},
      AnalyticAt ℂ a w → AnalyticAt ℂ b w → AnalyticAt ℂ c w → AnalyticAt ℂ d w →
      ∀ u : Index, AnalyticAt ℂ (fun v => ft2Coord j (a v) (b v) (c v) (d v) u) w := by
    intro a b c d w ha hb hc hd u
    unfold ft2Coord
    split_ifs <;> assumption
  have hbase : AnalyticAt ℂ (fun w : P9Pt => ft2RayBase j w (p1Other i.2, p1Other i.1))
      (k5Transition i j z) := by
    have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) (k5Transition i j z) := fun m =>
      (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _
    unfold ft2RayBase
    exact hcoord ((hp 0).fun_add ((hp 4).fun_mul (hp 3))) (hp 1) (hp 3).fun_neg analyticAt_const _
  have heq : (fun w : P9Pt => ft2HitTime i j w) =
      fun w => ft2Sign i * ft2RayBase j (k5Transition i j w) (p1Other i.2, p1Other i.1) := by
    funext w; unfold ft2HitTime ft2RayPoint; simp only [zero_smul, add_zero]
  rw [heq]
  exact analyticAt_const.fun_mul (AnalyticAt.comp (g := fun w : P9Pt =>
    ft2RayBase j w (p1Other i.2, p1Other i.1)) (f := k5Transition i j) hbase htr)


private theorem ft14ta_flat_rayPoint_analytic (i : K5Chart) (a : Index) :
    AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => ft2RayPoint i p.1 p.2 a) Set.univ := by
  intro p _
  have hcoord : ∀ {u1 u2 u3 u4 : P9Pt × ℂ → ℂ},
      AnalyticAt ℂ u1 p → AnalyticAt ℂ u2 p → AnalyticAt ℂ u3 p → AnalyticAt ℂ u4 p →
      AnalyticAt ℂ (fun v => ft2Coord i (u1 v) (u2 v) (u3 v) (u4 v) a) p := by
    intro u1 u2 u3 u4 h1 h2 h3 h4
    unfold ft2Coord; split_ifs <;> assumption
  have hz : ∀ m : Fin 5, AnalyticAt ℂ (fun v : P9Pt × ℂ => v.1 m) p := fun m =>
    AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Prod.fst)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt p.1) analyticAt_fst
  have hb : AnalyticAt ℂ (fun v : P9Pt × ℂ => ft2RayBase i v.1 a) p := by
    unfold ft2RayBase
    exact hcoord ((hz 0).fun_add ((hz 4).fun_mul (hz 3))) (hz 1) (hz 3).fun_neg analyticAt_const
  have hd : AnalyticAt ℂ (fun v : P9Pt × ℂ => ft2RayDir i v.1 a) p := by
    have e : (fun v : P9Pt × ℂ => ft2RayDir i v.1 a) =
        fun v => ft2Sign i * ft2Coord i (v.1 2 * v.1 4) (-v.1 4) (-v.1 2) 1 a := funext fun _ => by
      simp [ft2RayDir]
    rw [e]
    exact analyticAt_const.fun_mul
      (hcoord ((hz 2).fun_mul (hz 4)) (hz 4).fun_neg (hz 2).fun_neg analyticAt_const)
  have e : (fun v : P9Pt × ℂ => ft2RayPoint i v.1 v.2 a) =
      fun v => ft2RayBase i v.1 a + v.2 * ft2RayDir i v.1 a := funext fun _ => by
    simp [ft2RayPoint]
  rw [e]
  exact hb.fun_add (analyticAt_snd.fun_mul hd)


private theorem ft14ta_exists_analytic_hit_offset [TractorHyp T_5_1_flat_transition_analytic_at] [TractorHyp T_5_jet_coeff_basic] [TractorHyp T_6_amp_coeff_spatial_deriv] [TractorHyp T_6_jet_coeff_trunc_formula] [TractorHyp T_6_jet_multivariate_comp_inner] [TractorHyp T_6_jet_trunc_residue] [TractorHyp T_5_ft14_step_jet_calculus_v1] [TractorHyp T_5_ft14_step_optical_ode_v1] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0) :
    ∃ α_hit : ℂ → K5Chart → K5Chart → P9Pt → ℂ,
      (∀ i j, ∀ z ∈ C.overlap i j,
        AnalyticAt ℂ (fun v : ℂ × P9Pt => α_hit v.1 i j v.2) (0, z)) ∧
      ∀ i j, ∀ z ∈ C.overlap i j,
        jetTrunc (N + 1) (fun ε => α_hit ε i j z) =
          jetTrunc (N + 1) (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z)) := by
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hchart_open : ∀ i : K5Chart, IsOpen (C.chart i) := fun i => by
    rw [← (hGraph.1.2.2.1 i).1]
    exact (hGraph.1.2.1 i i).1
  have hres_pt := ft14_stage_point_residue C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  let xk : K5Chart → ℕ → P9Pt → ℂ → MPt := fun i k z t a =>
    ampTaylorCoeff (fun ε => R.lift.rayPoint ε i z t a) k
  let τk : K5Chart → K5Chart → ℕ → P9Pt → ℂ := fun i j k z =>
    ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z) k
  let αk : K5Chart → ℕ → P9Pt → ℂ → ℂ := fun i k z t =>
    ampTaylorCoeff (fun ε => sourceReadoutAffineOffset R ε i z t) k
  -- Step 1: Joint holomorphicity of `xk i k` on `C.chart i ×ˢ ball 0 ρ₀` for `k ≤ N + 1`
  have hxk_holo : ∀ i : K5Chart, ∀ k : ℕ, k ≤ N + 1 → ∀ a : Index,
      AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => xk i k p.1 p.2 a) (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := by
    intro i k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero =>
        intro a p hp
        refine (ft14ta_flat_rayPoint_analytic i a p (Set.mem_univ p)).congr ?_
        refine Filter.eventually_of_mem ((hchart_open i).prod isOpen_ball |>.mem_nhds hp) fun q hq => ?_
        have hfl := (ft14_flat_ray_eq C d B R hGraph hCan hq.1 hq.2).1
        show ft2RayPoint i q.1 q.2 a = ampTaylorCoeff (fun ε => R.lift.rayPoint ε i q.1 q.2 a) 0
        simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
          iteratedDeriv_zero]
        exact (congrFun hfl a).symm
      | succ m =>
        have hprev_holo : ∀ j < m + 1, ∀ b : Index,
            AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => xk i j p.1 p.2 b)
              (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := fun j hj b => ih j hj (by omega) b
        let V : ℂ × (P9Pt × MPt) → MPt := fun p a =>
          ∑ b : Index, (R.lift.auxMetric p.1 p.2.2)⁻¹ a b *
            fderiv ℂ (fun y' => R.lift.graph p.1 i y' ![p.2.1 2, p.2.1 4]) p.2.2 (Pi.single b 1)
        have hVA : ∀ z ∈ C.chart i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ a : Index,
            AnalyticAt ℂ (fun p : ℂ × (P9Pt × MPt) => V p a) (0, (z, y)) := by
          intro z hz y hy a
          have hq_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir :=
            (pi_norm_lt_iff (by linarith [hGraph.2.2.2.1])).2 fun q => by
              fin_cases q
              · exact (hfit.2.1 i z hz).1
              · exact (hfit.2.1 i z hz).2.1
          have hG3 : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2)
              (0, y, ![z 2, z 4]) :=
            hCan.2.2.2.2.2.2.2.2.2.2.1.1 i y (by rw [hCan.1]; exact hy) ![z 2, z 4]
              (by rw [hCan.2.1]; exact hq_in)
          have hAA : ∀ p q : Index,
              AnalyticAt ℂ (fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 p q) (0, y) := fun p q =>
            hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) p q
          have hAdet : (R.lift.auxMetric 0 y).det ≠ 0 :=
            (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
          have hAinv : ∀ b : Index, AnalyticAt ℂ
              (fun p : ℂ × (P9Pt × MPt) => (R.lift.auxMetric p.1 p.2.2)⁻¹ a b) (0, (z, y)) :=
            fun b => AnalyticAt.comp (g := fun u : ℂ × MPt => (R.lift.auxMetric u.1 u.2)⁻¹ a b)
              (f := fun p : ℂ × (P9Pt × MPt) => (p.1, p.2.2))
              (AnalyticMatrixInverse.analyticAt_inverse_component
                (fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2) hAA hAdet a b)
              (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd))
          have hGfd : ∀ b : Index, AnalyticAt ℂ
              (fun p : ℂ × (P9Pt × MPt) =>
                fderiv ℂ (fun y' => R.lift.graph p.1 i y' ![p.2.1 2, p.2.1 4]) p.2.2
                  (Pi.single b 1)) (0, (z, y)) := fun b => by
            let map3 : ℂ × (P9Pt × MPt) → ℂ × MPt × K5Dir :=
              fun p => (p.1, p.2.2, ![p.2.1 2, p.2.1 4])
            have hmap3 : AnalyticAt ℂ map3 (0, (z, y)) := by
              have hq : AnalyticAt ℂ (fun p : ℂ × (P9Pt × MPt) => (![p.2.1 2, p.2.1 4] : K5Dir))
                  (0, (z, y)) := AnalyticAt.pi fun q => by
                fin_cases q
                · exact AnalyticAt.comp (g := fun w : P9Pt => w 2)
                    (f := fun p : ℂ × (P9Pt × MPt) => p.2.1)
                    ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z)
                    (analyticAt_fst.comp analyticAt_snd)
                · exact AnalyticAt.comp (g := fun w : P9Pt => w 4)
                    (f := fun p : ℂ × (P9Pt × MPt) => p.2.1)
                    ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z)
                    (analyticAt_fst.comp analyticAt_snd)
              exact analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod hq)
            have hlin0 : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
                fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2) v
                  ((0 : ℂ), (Pi.single b 1, (0 : K5Dir)))) (0, y, ![z 2, z 4]) := by
              let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
                ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
              exact AnalyticAt.comp (g := ev)
                (f := fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2))
                (ev.analyticAt _) hG3.fderiv
            have hlin : AnalyticAt ℂ (fun p : ℂ × (P9Pt × MPt) =>
                fderiv ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (map3 p)
                  ((0 : ℂ), (Pi.single b 1, (0 : K5Dir)))) (0, (z, y)) :=
              AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
                fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2) v
                  ((0 : ℂ), (Pi.single b 1, (0 : K5Dir)))) (f := map3) hlin0 hmap3
            refine hlin.congr ?_
            exact (hmap3.continuousAt.eventually hG3.eventually_analyticAt).mono fun p hp => by
              have hcomp := hp.differentiableAt.hasFDerivAt.comp p.2.2
                ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2.2).prodMk
                  ((hasFDerivAt_id p.2.2).prodMk (hasFDerivAt_const (𝕜 := ℂ) ![p.2.1 2, p.2.1 4] p.2.2)))
              have hfd_eq : fderiv ℂ (fun y' => R.lift.graph p.1 i y' ![p.2.1 2, p.2.1 4]) p.2.2 = _ :=
                hcomp.fderiv
              dsimp only
              rw [hfd_eq]
              rfl
          exact Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAinv b).fun_mul (hGfd b)
        have hV0_const : ∀ z ∈ C.chart i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ a : Index,
            V (0, (z, y)) a = ft2RayDir i z a := by
          intro z _ y hy a
          have haux0 := ft14_auxMetric_zero_eq_flat C d B R hGraph hCan hy
          have hG0 : (fun y' => R.lift.graph 0 i y' ![z 2, z 4]) =ᶠ[𝓝 y]
              fun y' => ft2FlatScalar i y' ![z 2, z 4] :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun u hu => by
              rw [hCan.2.2.2.1]
              show jetLift (N + 1) (C.graph i u ![z 2, z 4]) 0 = ft2FlatScalar i u ![z 2, z 4]
              rw [ft14j_jetLift_zero]
              exact hGraph.2.2.2.2.2.2.2.1 i u hu ![z 2, z 4]
          have hclm : (fun u => ft2FlatScalar i u ![z 2, z 4]) = ⇑(ft2ScalarCLM i ![z 2, z 4]) :=
            funext fun u => by simp [ft2ScalarCLM, ft2FlatScalar]
          dsimp only [V]
          rw [haux0, Matrix.inv_eq_right_inv FixedTangent.metric_mul_self, hG0.fderiv_eq (𝕜 := ℂ),
            hclm, ContinuousLinearMap.fderiv]
          have hfd_b : ∀ b : Index, ft2ScalarCLM i ![z 2, z 4] (Pi.single b 1) =
              FixedTangent.metric.mulVec (ft2RayDir i z) b := fun b => by
            have h1 : ft2ScalarCLM i ![z 2, z 4] (Pi.single b 1) =
                ft2FlatScalar i (Pi.single b 1) ![z 2, z 4] := by simp [ft2ScalarCLM, ft2FlatScalar]
            rw [h1]
            have h2 : metricPair FixedTangent.metric (ft2RayDir i z) (Pi.single b 1) =
                ft2FlatScalar i (Pi.single b 1) ![z 2, z 4] := by
              rcases i with ⟨_ | _, _ | _⟩ <;>
                simp [metricPair, ft2RayDir, ft2Coord, ft2Sign, ft2FlatScalar, dotProduct,
                  Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric,
                  epsilonLower, p1Hat, p1Other] <;> ring
            rw [← h2]
            simp only [metricPair, dotProduct, Matrix.mulVec]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single b]
            · simp only [Pi.single_eq_same, FixedTangent.metric_symmetric c b, mul_comm, one_mul]
            · intro e _ heb; simp [Pi.single_eq_of_ne heb]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          simp_rw [hfd_b]
          have hmv : (∑ b : Index, FixedTangent.metric a b *
              FixedTangent.metric.mulVec (ft2RayDir i z) b) =
              (FixedTangent.metric * FixedTangent.metric).mulVec (ft2RayDir i z) a := by
            rw [← Matrix.mulVec_mulVec]; rfl
          rw [hmv, FixedTangent.metric_mul_self, Matrix.one_mulVec]
        let Xprev : ℂ → P9Pt → ℂ → MPt := fun ε z t b =>
          ∑ j ∈ Finset.range (m + 1), xk i j z t b * ε ^ j
        let hRHS : Index → P9Pt × ℂ → ℂ := fun a p =>
          ampTaylorCoeff (fun ε => V (ε, (p.1, Xprev ε p.1 p.2)) a) (m + 1)
        have hRHS_holo : ∀ a : Index,
            AnalyticOnNhd ℂ (hRHS a) (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := by
          intro a ⟨z₀, t₀⟩ ⟨hz₀, ht₀⟩
          have hXprevA : AnalyticAt ℂ (fun q : ℂ × (P9Pt × ℂ) => Xprev q.1 q.2.1 q.2.2)
              (0, (z₀, t₀)) := AnalyticAt.pi fun b =>
            Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun j hj =>
              (AnalyticAt.comp (g := fun p : P9Pt × ℂ => xk i j p.1 p.2 b) (f := Prod.snd)
                (hprev_holo j (Finset.mem_range.1 hj) b (z₀, t₀) ⟨hz₀, ht₀⟩) analyticAt_snd).fun_mul
                (analyticAt_fst.pow j)
          have hXprev0 : Xprev 0 z₀ t₀ = ft2RayPoint i z₀ t₀ := by
            funext b
            dsimp only [Xprev]
            rw [Finset.sum_range_succ']
            have hrest : ∑ j ∈ Finset.range m, xk i (j + 1) z₀ t₀ b * (0 : ℂ) ^ (j + 1) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
            rw [hrest, zero_add, pow_zero, mul_one]
            show ampTaylorCoeff (fun ε => R.lift.rayPoint ε i z₀ t₀ b) 0 = _
            simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
              iteratedDeriv_zero]
            exact congrFun (ft14_flat_ray_eq C d B R hGraph hCan hz₀ ht₀).1 b
          have hcompA : AnalyticAt ℂ (fun q : ℂ × (P9Pt × ℂ) =>
              V (q.1, (q.2.1, Xprev q.1 q.2.1 q.2.2)) a) (0, (z₀, t₀)) := by
            have hy0 : Xprev 0 z₀ t₀ ∈ ball (0 : MPt) r_pt := by
              rw [hXprev0]; exact ft14_flat_ray_in_ball hfit hz₀ ht₀
            exact AnalyticAt.comp (g := fun p : ℂ × (P9Pt × MPt) => V p a)
              (f := fun q : ℂ × (P9Pt × ℂ) => (q.1, (q.2.1, Xprev q.1 q.2.1 q.2.2)))
              (hVA z₀ hz₀ _ hy0 a)
              (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod hXprevA))
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hcompA.eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ (fun q : ℂ × (P9Pt × ℂ) =>
              V (q.1, (q.2.1, Xprev q.1 q.2.1 q.2.2)) a) (ball (0 : ℂ) δ ×ˢ ball (z₀, t₀) δ) :=
            fun q hq => hball (by rw [← ball_prod_same]; exact hq)
          exact (C_6_amp_coeff_spatial_deriv (P9Pt × ℂ) (ball (z₀, t₀) δ) δ _ isOpen_ball hδ hAon).1
            (m + 1) (z₀, t₀) (mem_ball_self hδ)
        have hx0_holo : ∀ a : Index,
            AnalyticOnNhd ℂ (fun z : P9Pt => xk i (m + 1) z 0 a) (C.chart i) := by
          intro a z₀ hz₀
          have hB := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 i z₀ (Or.inl (Or.inl hz₀))).1 a
          have hB2 : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 i p.2 0 a) (0, z₀) :=
            AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 a)
              (f := fun p : ℂ × P9Pt => (p.1, p.2, (0 : ℂ))) hB
              (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB2.eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 i p.2 0 a)
              (ball (0 : ℂ) δ ×ˢ ball z₀ δ) :=
            fun p hp => hball (by rw [← ball_prod_same]; exact hp)
          exact (C_6_amp_coeff_spatial_deriv P9Pt (ball z₀ δ) δ _ isOpen_ball hδ hAon).1
            (m + 1) z₀ (mem_ball_self hδ)
        intro a
        refine ft14j_antideriv_holo (f := fun z t => xk i (m + 1) z t a) (hchart_open i) hρ₀
          (hx0_holo a) (hRHS_holo a) (fun _ _ => rfl) fun z hz t ht => ?_
        have hxA_t : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, t) :=
          (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t (by rw [hCan.2.2.1]; exact ht)).1 a
        obtain ⟨hAk, hder_eq⟩ := ft14j_ampTaylorCoeff_deriv_snd hxA_t (m + 1)
        have hder_val : deriv (fun s => xk i (m + 1) z s a) t = hRHS a (z, t) := by
          rw [hder_eq]
          have hz_ov : z ∈ C.overlap i i := by rw [(hGraph.1.2.2.1 i).1]; exact hz
          have hxt_in : R.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt :=
            (ft14_flat_ray_eq C d B R hGraph hCan hz ht).2
          have hxp_eps : ∀ b : Index, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z t b) 0 := fun b =>
            AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 b)
              (f := fun ε : ℂ => (ε, t))
              ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
                (by rw [hCan.2.2.1]; exact ht)).1 b) (analyticAt_id.prod analyticAt_const)
          have hxd_eps : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) t b) 0 :=
            fun b => by
              have hxb := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
                (by rw [hCan.2.2.1]; exact ht)).1 b
              have h1 : AnalyticAt ℂ (fun ε => deriv (fun u => R.lift.rayPoint ε i z u b) t) 0 :=
                AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun u => R.lift.rayPoint v.1 i z u b) v.2)
                  (f := fun ε : ℂ => (ε, t)) (ft14j_analyticAt_deriv_snd hxb)
                  (analyticAt_id.prod analyticAt_const)
              refine h1.congr ?_
              have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index,
                  AnalyticAt ℂ (fun u => R.lift.rayPoint ε i z u c) t := by
                rw [Filter.eventually_all]; intro c
                have hxc := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
                  (by rw [hCan.2.2.1]; exact ht)).1 c
                exact ((continuousAt_id.prodMk
                  (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
                  hxc.eventually_analyticAt).mono fun ε hε =>
                  AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 c)
                    (f := fun u : ℂ => (ε, u)) hε (analyticAt_const.prod analyticAt_id)
              exact hev.mono fun ε hε => by
                have hpi : HasDerivAt (R.lift.rayPoint ε i z)
                    (fun c => deriv (fun u => R.lift.rayPoint ε i z u c) t) t :=
                  ft14j_hasDerivAt_pi fun c => (hε c).differentiableAt.hasDerivAt
                exact (congrFun hpi.deriv b).symm
          have hdeq_coord : (fun ε => deriv (fun s => R.lift.rayPoint ε i z s a) t) =ᶠ[𝓝 (0 : ℂ)]
              fun ε => deriv (R.lift.rayPoint ε i z) t a := by
            have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index,
                AnalyticAt ℂ (fun u => R.lift.rayPoint ε i z u c) t := by
              rw [Filter.eventually_all]; intro c
              have hxc := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
                (by rw [hCan.2.2.1]; exact ht)).1 c
              exact ((continuousAt_id.prodMk
                (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
                hxc.eventually_analyticAt).mono fun ε hε =>
                AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 c)
                  (f := fun u : ℂ => (ε, u)) hε (analyticAt_const.prod analyticAt_id)
            exact hev.mono fun ε hε => by
              have hpi : HasDerivAt (R.lift.rayPoint ε i z)
                  (fun c => deriv (fun u => R.lift.rayPoint ε i z u c) t) t :=
                ft14j_hasDerivAt_pi fun c => (hε c).differentiableAt.hasDerivAt
              exact (congrFun hpi.deriv a).symm
          have hAx_eps : ∀ p q : Index,
              AnalyticAt ℂ (fun ε => R.lift.auxMetric ε (R.lift.rayPoint ε i z t) p q) 0 := fun p q =>
            AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 p q)
              (f := fun ε => (ε, R.lift.rayPoint ε i z t))
              (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hxt_in) p q)
              (analyticAt_id.prod (AnalyticAt.pi hxp_eps))
          have hAdet : (R.lift.auxMetric 0 (R.lift.rayPoint 0 i z t)).det ≠ 0 :=
            (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hxt_in)).1
          have hAix_eps : ∀ p q : Index,
              AnalyticAt ℂ (fun ε => (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ p q) 0 :=
            fun p q => AnalyticMatrixInverse.analyticAt_inverse_component
              (fun ε => R.lift.auxMetric ε (R.lift.rayPoint ε i z t)) hAx_eps hAdet p q
          have hfd_eps : ∀ b : Index, AnalyticAt ℂ (fun ε =>
              fderiv ℂ (fun y' => R.lift.graph ε i y' ![z 2, z 4]) (R.lift.rayPoint ε i z t)
                (Pi.single b 1)) 0 := fun b => by
            have hq_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir :=
              (pi_norm_lt_iff (by linarith [hGraph.2.2.2.1])).2 fun q => by
                fin_cases q
                · exact (hfit.2.1 i z hz).1
                · exact (hfit.2.1 i z hz).2.1
            have hG3 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 i (R.lift.rayPoint 0 i z t)
              (by rw [hCan.1]; exact hxt_in) ![z 2, z 4] (by rw [hCan.2.1]; exact hq_in)
            have hmap : AnalyticAt ℂ (fun ε : ℂ => (ε, R.lift.rayPoint ε i z t, (![z 2, z 4] : K5Dir))) 0 :=
              analyticAt_id.prod ((AnalyticAt.pi hxp_eps).prod analyticAt_const)
            have hlin0 : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
                fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2) v
                  ((0 : ℂ), (Pi.single b 1, (0 : K5Dir))))
                (0, R.lift.rayPoint 0 i z t, ![z 2, z 4]) := by
              let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
                ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
              exact AnalyticAt.comp (g := ev)
                (f := fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2))
                (ev.analyticAt _) hG3.fderiv
            have hlin : AnalyticAt ℂ (fun ε => fderiv ℂ (fun v : ℂ × MPt × K5Dir =>
                R.lift.graph v.1 i v.2.1 v.2.2) (ε, R.lift.rayPoint ε i z t, ![z 2, z 4])
                ((0 : ℂ), (Pi.single b 1, (0 : K5Dir)))) 0 :=
              AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
                fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2) v
                  ((0 : ℂ), (Pi.single b 1, (0 : K5Dir))))
                (f := fun ε : ℂ => (ε, R.lift.rayPoint ε i z t, (![z 2, z 4] : K5Dir))) hlin0 hmap
            refine hlin.congr ?_
            exact (hmap.continuousAt.eventually hG3.eventually_analyticAt).mono fun ε hε => by
              have hcomp := hε.differentiableAt.hasFDerivAt.comp (R.lift.rayPoint ε i z t)
                ((hasFDerivAt_const (𝕜 := ℂ) ε (R.lift.rayPoint ε i z t)).prodMk
                  ((hasFDerivAt_id (R.lift.rayPoint ε i z t)).prodMk
                    (hasFDerivAt_const (𝕜 := ℂ) (![z 2, z 4] : K5Dir) (R.lift.rayPoint ε i z t))))
              have hfd_eq : fderiv ℂ (fun y' => R.lift.graph ε i y' ![z 2, z 4])
                  (R.lift.rayPoint ε i z t) = _ := hcomp.fderiv
              dsimp only
              rw [hfd_eq]
              rfl
          have hvel_eq : jetTrunc (N + 1) (fun ε => deriv (fun s => R.lift.rayPoint ε i z s a) t) =
              jetTrunc (N + 1) (fun ε => V (ε, (z, R.lift.rayPoint ε i z t)) a) := by
            rw [ft14j_jetTrunc_congr (N + 1) hdeq_coord]
            have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (R.lift.auxMetric ε (R.lift.rayPoint ε i z t)).det ≠ 0 :=
              (AnalyticMatrixInverse.analyticAt_det _ hAx_eps).continuousAt.eventually_ne hAdet
            have h1 : (fun ε => deriv (R.lift.rayPoint ε i z) t a) =ᶠ[𝓝 (0 : ℂ)]
                fun ε => ∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                  metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                    (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1) := by
              refine hdet_ev.mono fun ε hε => ?_
              have hmp : ∀ b : Index, metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                  (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1) =
                  ∑ c : Index, R.lift.auxMetric ε (R.lift.rayPoint ε i z t) b c *
                    deriv (R.lift.rayPoint ε i z) t c := fun b => by
                simp only [metricPair, dotProduct, Matrix.mulVec]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_eq_single b]
                · simp only [Pi.single_eq_same, mul_one]
                  rw [hCan.2.2.2.2.2.1, ft14_trialMetricOfGraph_symm _ ε _ c b, mul_comm]
                · intro e _ heb; simp [Pi.single_eq_of_ne heb]
                · intro hm; exact absurd (Finset.mem_univ b) hm
              simp_rw [hmp]
              calc deriv (R.lift.rayPoint ε i z) t a
                  = ∑ c : Index, (if a = c then (1 : ℂ) else 0) * deriv (R.lift.rayPoint ε i z) t c := by
                      simp
                _ = ∑ c : Index, (∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                      R.lift.auxMetric ε (R.lift.rayPoint ε i z t) b c) *
                      deriv (R.lift.rayPoint ε i z) t c := by
                      refine Finset.sum_congr rfl fun c _ => ?_
                      have hm : (∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                          R.lift.auxMetric ε (R.lift.rayPoint ε i z t) b c) =
                          ((R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ *
                            R.lift.auxMetric ε (R.lift.rayPoint ε i z t)) a c := rfl
                      rw [hm, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε), Matrix.one_apply]
                _ = _ := by
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
            have hmpA : ∀ b : Index, AnalyticAt ℂ (fun ε =>
                metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                  (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1)) 0 := fun b => by
              have e : (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                  (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1)) =
                  fun ε => ∑ c : Index, deriv (R.lift.rayPoint ε i z) t c *
                    R.lift.auxMetric ε (R.lift.rayPoint ε i z t) c b := funext fun ε => by
                simp only [metricPair, dotProduct, Matrix.mulVec]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_eq_single b]
                · simp
                · intro e _ heb; simp [Pi.single_eq_of_ne heb]
                · intro hm; exact absurd (Finset.mem_univ b) hm
              rw [e]
              exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hxd_eps c).fun_mul (hAx_eps c b)
            rw [ft14j_jetTrunc_congr (N + 1) h1,
              ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun b _ => (hAix_eps a b).fun_mul (hmpA b)]
            show ∑ b : Index, jetTrunc (N + 1) (fun ε => (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                  (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1)) =
              jetTrunc (N + 1) (fun ε => ∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                fderiv ℂ (fun y' => R.lift.graph ε i y' ![z 2, z 4]) (R.lift.rayPoint ε i z t)
                  (Pi.single b 1))
            rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun b _ => (hAix_eps a b).fun_mul (hfd_eps b)]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [ft14j_jetTrunc_mul (N + 1) (hAix_eps a b) (hmpA b),
              ft14j_jetTrunc_mul (N + 1) (hAix_eps a b) (hfd_eps b)]
            have hray := hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i i z hz_ov
            have hv := hray.2.2.2.1 t (by rw [hCan.2.2.1]; exact ht) (Pi.single b 1)
            rw [hCan.2.2.2.2.2.2.2.2.1] at hv
            rw [hv]
          have hV_const_z : ∀ᶠ y in 𝓝 (R.lift.rayPoint 0 i z t),
              V (0, (z, y)) a = V (0, (z, R.lift.rayPoint 0 i z t)) a :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hxt_in) fun y hy => by
              rw [hV0_const z hz y hy a, hV0_const z hz _ hxt_in a]
          have hXprev_eps : ∀ b : Index, AnalyticAt ℂ (fun ε => Xprev ε z t b) 0 := fun b =>
            Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun j _ =>
              analyticAt_const.fun_mul (analyticAt_id.pow j)
          have hjet_m : jetTruncVec m (fun ε => R.lift.rayPoint ε i z t) =
              jetTruncVec m (fun ε => Xprev ε z t) := by
            funext b
            exact (ft14j_jetTrunc_polySum m (fun ε => R.lift.rayPoint ε i z t b)).symm
          have hVz_A : AnalyticAt ℂ (fun q : ℂ × MPt => V (q.1, (z, q.2)) a)
              (0, R.lift.rayPoint 0 i z t) :=
            AnalyticAt.comp (g := fun p : ℂ × (P9Pt × MPt) => V p a)
              (f := fun q : ℂ × MPt => (q.1, (z, q.2)))
              (hVA z hz _ hxt_in a) (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
          have hV_eq := ft14j_jetTrunc_comp_succ_of_const_zero m
            (fun q : ℂ × MPt => V (q.1, (z, q.2)) a) (fun ε => R.lift.rayPoint ε i z t)
            (fun ε => Xprev ε z t) hVz_A hxp_eps hXprev_eps hV_const_z hjet_m
          have hc1 := (ft14j_jetTrunc_eq_iff (N + 1) _ _).1 hvel_eq (m + 1) hk
          have hc2 := (ft14j_jetTrunc_eq_iff (m + 1) _ _).1 hV_eq (m + 1) le_rfl
          exact hc1.trans hc2
        rw [← hder_val]
        exact hAk.differentiableAt.hasDerivAt
  -- Step 2: Holomorphicity of `τk i j k` on `C.overlap i j` for `k ≤ N + 1`
  have hτk_holo : ∀ i j : K5Chart, ∀ k : ℕ, k ≤ N + 1 →
      AnalyticOnNhd ℂ (τk i j k) (C.overlap i j) := by
    intro i j k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero =>
        intro z₀ hz₀
        have hz_k5 : z₀ ∈ k5Overlap i j := hres_pt.1 i j z₀ hz₀
        refine (ft14ta_hitTime_flat_analytic i j hz_k5).congr ?_
        refine Filter.eventually_of_mem ((hGraph.1.2.1 i j).1.mem_nhds hz₀) fun z hz => ?_
        show ft2HitTime i j z = ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z) 0
        simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
          iteratedDeriv_zero]
        exact (hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz).symm
      | succ m =>
        let b : Index := (p1Other i.2, p1Other i.1)
        let Xtail : ℂ × (P9Pt × ℂ) → ℂ := fun p =>
          ∑ l ∈ Finset.range (N + 1), p.1 ^ (l + 1) * xk i (l + 1) p.2.1 p.2.2 b
        let τprev : ℂ → P9Pt → ℂ := fun ε z =>
          ∑ l ∈ Finset.range (m + 1), τk i j l z * ε ^ l
        have hprev_τ : ∀ l < m + 1, AnalyticOnNhd ℂ (τk i j l) (C.overlap i j) :=
          fun l hl => ih l hl (by omega)
        let RHS : ℂ × P9Pt → ℂ := fun p =>
          R.lift.rayPoint p.1 j (ft4PolyTransition C.point p.1 i j p.2) 0 b
        have hRHS_ana : ∀ z ∈ C.overlap i j, AnalyticAt ℂ RHS (0, z) := by
          intro z hz
          have hφA : AnalyticAt ℂ (fun p : ℂ × P9Pt => ft4PolyTransition C.point p.1 i j p.2) (0, z) :=
            AnalyticAt.pi fun q => by
              have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz q
              rw [hCan.2.2.2.2.2.2.2.1] at hpt
              exact hpt.1
          have hw_base : ft4PolyTransition C.point 0 i j z ∈ readoutRayBase C R j := by
            right
            rw [Set.mem_iUnion]
            refine ⟨i, ?_⟩
            show ∃ w ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z =
              match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
            refine ⟨z, hz, ?_⟩
            simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
          have hB := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 b
          exact AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2 b)
            (f := fun p : ℂ × P9Pt => (p.1, ft4PolyTransition C.point p.1 i j p.2, (0 : ℂ)))
            hB (analyticAt_fst.prod (hφA.prod analyticAt_const))
        let rhs_coeff : P9Pt → ℂ := fun z => ampTaylorCoeff (fun ε => RHS (ε, z)) (m + 1)
        let tail_coeff : P9Pt → ℂ := fun z =>
          ampTaylorCoeff (fun ε => Xtail (ε, (z, τprev ε z))) (m + 1)
        have hrhs_holo : AnalyticOnNhd ℂ rhs_coeff (C.overlap i j) := by
          intro z₀ hz₀
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hRHS_ana z₀ hz₀).eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ RHS (ball (0 : ℂ) δ ×ˢ ball z₀ δ) :=
            fun p hp => hball (by rw [← ball_prod_same]; exact hp)
          exact (C_6_amp_coeff_spatial_deriv P9Pt (ball z₀ δ) δ RHS isOpen_ball hδ hAon).1
            (m + 1) z₀ (mem_ball_self hδ)
        have htail_holo : AnalyticOnNhd ℂ tail_coeff (C.overlap i j) := by
          intro z₀ hz₀
          have hτpA : AnalyticAt ℂ (fun p : ℂ × P9Pt => τprev p.1 p.2) (0, z₀) :=
            Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun l hl =>
              (AnalyticAt.comp (g := τk i j l) (f := Prod.snd)
                (hprev_τ l (Finset.mem_range.1 hl) z₀ hz₀) analyticAt_snd).fun_mul
                (analyticAt_fst.pow l)
          have hτp0 : τprev 0 z₀ = ft2HitTime i j z₀ := by
            dsimp only [τprev]
            rw [Finset.sum_range_succ']
            have hrest : ∑ l ∈ Finset.range m, τk i j (l + 1) z₀ * (0 : ℂ) ^ (l + 1) = 0 :=
              Finset.sum_eq_zero fun l _ => by rw [zero_pow (Nat.succ_ne_zero l), mul_zero]
            rw [hrest, zero_add, pow_zero, mul_one]
            show ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z₀) 0 = _
            simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
              iteratedDeriv_zero]
            exact hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z₀ hz₀
          have hhit_in : τprev 0 z₀ ∈ ball (0 : ℂ) ρ₀ := by
            rw [hτp0, mem_ball_zero_iff]
            exact hfit.2.2 i j z₀ hz₀
          have hXtailA : AnalyticAt ℂ Xtail (0, (z₀, τprev 0 z₀)) :=
            Finset.analyticAt_fun_sum (Finset.range (N + 1)) fun l hl =>
              (analyticAt_fst.pow (l + 1)).fun_mul
                (AnalyticAt.comp (g := fun p : P9Pt × ℂ => xk i (l + 1) p.1 p.2 b) (f := Prod.snd)
                  (hxk_holo i (l + 1) (by have := Finset.mem_range.1 hl; omega) b
                    (z₀, τprev 0 z₀) ⟨(hGraph.1.2.1 i j).2 hz₀, hhit_in⟩) analyticAt_snd)
          have hcompA : AnalyticAt ℂ (fun p : ℂ × P9Pt => Xtail (p.1, (p.2, τprev p.1 p.2))) (0, z₀) :=
            AnalyticAt.comp (g := Xtail) (f := fun p : ℂ × P9Pt => (p.1, (p.2, τprev p.1 p.2)))
              hXtailA (analyticAt_fst.prod (analyticAt_snd.prod hτpA))
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hcompA.eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ (fun p : ℂ × P9Pt => Xtail (p.1, (p.2, τprev p.1 p.2)))
              (ball (0 : ℂ) δ ×ˢ ball z₀ δ) :=
            fun p hp => hball (by rw [← ball_prod_same]; exact hp)
          exact (C_6_amp_coeff_spatial_deriv P9Pt (ball z₀ δ) δ _ isOpen_ball hδ hAon).1
            (m + 1) z₀ (mem_ball_self hδ)
        intro z₀ hz₀
        have hform_ana : AnalyticAt ℂ (fun z => ft2Sign i * (rhs_coeff z - tail_coeff z)) z₀ :=
          analyticAt_const.fun_mul ((hrhs_holo z₀ hz₀).fun_sub (htail_holo z₀ hz₀))
        refine hform_ana.congr ?_
        refine Filter.eventually_of_mem ((hGraph.1.2.1 i j).1.mem_nhds hz₀) fun z hz => ?_
        have hz_ch : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hz
        have hτA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 :=
          (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
        have hτ0 : R.lift.hitTime 0 i j z = ft2HitTime i j z :=
          hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
        have hτ0_in : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
          rw [hτ0, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
        have hray_land : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) =
            jetTrunc (N + 1) (fun ε => RHS (ε, z)) := by
          have h1 := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 b
          rw [hCan.2.2.2.2.2.2.2.1] at h1
          exact h1
        let Xpoly : ℂ × ℂ → ℂ := fun p =>
          ft2Sign i * p.2 + Xtail (p.1, (z, p.2))
        have hXpoly_eq : ∀ s ∈ ball (0 : ℂ) ρ₀,
            jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z s b - Xpoly (ε, s)) = 0 := by
          intro s hs
          have hxA_s : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z s b) 0 :=
            AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 b)
              (f := fun ε : ℂ => (ε, s))
              ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) s
                (by rw [hCan.2.2.1]; exact hs)).1 b) (analyticAt_id.prod analyticAt_const)
          have hx0_b : xk i 0 z s b = ft2Sign i * s := by
            show ampTaylorCoeff (fun ε => R.lift.rayPoint ε i z s b) 0 = ft2Sign i * s
            simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
              iteratedDeriv_zero]
            rw [(ft14_flat_ray_eq C d B R hGraph hCan hz_ch hs).1]
            dsimp only [b]
            rcases i with ⟨_ | _, _ | _⟩ <;>
              simp [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]
          have hXpoly_sum : (fun ε => Xpoly (ε, s)) =
              fun ε => ∑ l ∈ Finset.range (N + 2), xk i l z s b * ε ^ l := funext fun ε => by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, mul_one, hx0_b, Xpoly, Xtail]
            rw [add_comm]
            congr 1
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          have hXpA : AnalyticAt ℂ (fun ε => Xpoly (ε, s)) 0 := by
            rw [hXpoly_sum]
            exact Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
              analyticAt_const.fun_mul (analyticAt_id.pow l)
          rw [ft14j_jetTrunc_sub (N + 1) hxA_s hXpA, hXpoly_sum,
            ft14j_jetTrunc_polySum (N + 1), sub_self]
        have hXtail2A : AnalyticAt ℂ (fun p : ℂ × ℂ => Xtail (p.1, (z, p.2)))
            (0, R.lift.hitTime 0 i j z) :=
          Finset.analyticAt_fun_sum (Finset.range (N + 1)) fun l hl =>
            (analyticAt_fst.pow (l + 1)).fun_mul
              (AnalyticAt.comp (g := fun q : P9Pt × ℂ => xk i (l + 1) q.1 q.2 b)
                (f := fun p : ℂ × ℂ => (z, p.2))
                (hxk_holo i (l + 1) (by have := Finset.mem_range.1 hl; omega) b
                  (z, R.lift.hitTime 0 i j z) ⟨hz_ch, hτ0_in⟩)
                (analyticAt_const.prod analyticAt_snd))
        have hHdiffA : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b - Xpoly p)
            (0, R.lift.hitTime 0 i j z) :=
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
            (by rw [hCan.2.2.1]; exact hτ0_in)).1 b).fun_sub
            ((analyticAt_const.fun_mul analyticAt_snd).fun_add hXtail2A)
        have hcomp0 := ft14j_jetTrunc_comp_zero_scalar (N + 1)
          (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b - Xpoly p)
          (fun ε => R.lift.hitTime ε i j z) hHdiffA hτA
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) hXpoly_eq)
        have hray_A : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) 0 :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b)
            (f := fun ε => (ε, R.lift.hitTime ε i j z))
            ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
              (by rw [hCan.2.2.1]; exact hτ0_in)).1 b) (analyticAt_id.prod hτA)
        have hXtail_τA : AnalyticAt ℂ (fun ε => Xtail (ε, (z, R.lift.hitTime ε i j z))) 0 :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ => Xtail (p.1, (z, p.2)))
            (f := fun ε => (ε, R.lift.hitTime ε i j z)) hXtail2A (analyticAt_id.prod hτA)
        have hXpoly_τA : AnalyticAt ℂ (fun ε => Xpoly (ε, R.lift.hitTime ε i j z)) 0 :=
          (analyticAt_const.fun_mul hτA).fun_add hXtail_τA
        rw [ft14j_jetTrunc_sub (N + 1) hray_A hXpoly_τA] at hcomp0
        have hland_poly : jetTrunc (N + 1) (fun ε => ft2Sign i * R.lift.hitTime ε i j z +
            Xtail (ε, (z, R.lift.hitTime ε i j z))) = jetTrunc (N + 1) (fun ε => RHS (ε, z)) :=
          (sub_eq_zero.1 hcomp0).symm.trans hray_land
        have hXt_const : ∀ᶠ s : Fin 1 → ℂ in 𝓝 (fun _ => R.lift.hitTime 0 i j z),
            Xtail (0, (z, s 0)) = Xtail (0, (z, R.lift.hitTime 0 i j z)) :=
          Filter.Eventually.of_forall fun _ => by
            dsimp only [Xtail]
            simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero]
        have hXt_1A : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => Xtail (q.1, (z, q.2 0)))
            (0, fun _ => R.lift.hitTime 0 i j z) :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ => Xtail (p.1, (z, p.2)))
            (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) hXtail2A
            (analyticAt_fst.prod
              (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
                ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _)
                analyticAt_snd))
        have hτprev_eps : AnalyticAt ℂ (fun ε => τprev ε z) 0 :=
          Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun l _ =>
            analyticAt_const.fun_mul (analyticAt_id.pow l)
        have hjet_τ : jetTruncVec m (fun ε (_ : Fin 1) => R.lift.hitTime ε i j z) =
            jetTruncVec m (fun ε (_ : Fin 1) => τprev ε z) := by
          funext _; exact (ft14j_jetTrunc_polySum m _).symm
        have htail_eq := ft14j_jetTrunc_comp_succ_of_const_zero m
          (fun q : ℂ × (Fin 1 → ℂ) => Xtail (q.1, (z, q.2 0)))
          (fun ε _ => R.lift.hitTime ε i j z) (fun ε _ => τprev ε z)
          hXt_1A (fun _ => hτA) (fun _ => hτprev_eps) hXt_const hjet_τ
        have hcoeff_land := (ft14j_jetTrunc_eq_iff (N + 1) _ _).1 hland_poly (m + 1) hk
        have hcoeff_tail := (ft14j_jetTrunc_eq_iff (m + 1) _ _).1 htail_eq (m + 1) le_rfl
        have hadd_c : ampTaylorCoeff (fun ε => ft2Sign i * R.lift.hitTime ε i j z +
            Xtail (ε, (z, R.lift.hitTime ε i j z))) (m + 1) =
            ft2Sign i * τk i j (m + 1) z + tail_coeff z := by
          have h1 := ft14j_jetTrunc_add (m + 1)
            ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ft2Sign i) 0).fun_mul hτA) hXtail_τA
          rw [ft14j_jetTrunc_mul (m + 1)
            (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ft2Sign i) 0) hτA,
            ft14j_jetTrunc_const] at h1
          have h3 : jetCoeff (m + 1) (algebraMap ℂ (JetAlgebra (m + 1)) (ft2Sign i) *
              jetTrunc (m + 1) (fun ε => R.lift.hitTime ε i j z) +
              jetTrunc (m + 1) (fun ε => Xtail (ε, (z, R.lift.hitTime ε i j z)))) (m + 1) =
              ft2Sign i * τk i j (m + 1) z +
                ampTaylorCoeff (fun ε => Xtail (ε, (z, R.lift.hitTime ε i j z))) (m + 1) := by
            rw [(C_5_jet_coeff_basic (m + 1)).1, ← Algebra.smul_def,
              (C_5_jet_coeff_basic (m + 1)).2.1, C_6_jet_coeff_trunc_formula,
              C_6_jet_coeff_trunc_formula]
            simp [τk]
          have h4 := C_6_jet_coeff_trunc_formula (m + 1)
            (fun ε => ft2Sign i * R.lift.hitTime ε i j z + Xtail (ε, (z, R.lift.hitTime ε i j z)))
            (m + 1)
          rw [h1, h3] at h4
          simp only [le_refl, ↓reduceIte] at h4
          dsimp only at hcoeff_tail
          rw [← h4, hcoeff_tail]
        rw [hadd_c] at hcoeff_land
        have hsg : ft2Sign i * ft2Sign i = 1 := by unfold ft2Sign; split_ifs <;> norm_num
        calc ft2Sign i * (rhs_coeff z - tail_coeff z)
            = ft2Sign i * (ft2Sign i * τk i j (m + 1) z) := by
                dsimp only [rhs_coeff]
                rw [← hcoeff_land]
                ring
          _ = (ft2Sign i * ft2Sign i) * τk i j (m + 1) z := (mul_assoc _ _ _).symm
          _ = τk i j (m + 1) z := by rw [hsg, one_mul]
  -- Step 3: Joint holomorphicity of `αk i k` on `C.chart i ×ˢ ball 0 ρ₀` for `k ≤ N + 1`
  have hαk_holo : ∀ i : K5Chart, ∀ k : ℕ, k ≤ N + 1 →
      AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => αk i k p.1 p.2) (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := by
    intro i k hk
    let Xfull : ℂ → P9Pt → ℂ → MPt := fun ε z t a =>
      ∑ l ∈ Finset.range (N + 2), xk i l z t a * ε ^ l
    let hα : P9Pt × ℂ → ℂ := fun p =>
      ampTaylorCoeff (fun ε => (d ε (Xfull ε p.1 p.2))⁻¹ ^ 2) k
    have hα_holo : AnalyticOnNhd ℂ hα (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := by
      intro ⟨z₀, t₀⟩ ⟨hz₀, ht₀⟩
      have hXfA : AnalyticAt ℂ (fun q : ℂ × (P9Pt × ℂ) => Xfull q.1 q.2.1 q.2.2) (0, (z₀, t₀)) :=
        AnalyticAt.pi fun a =>
          Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l hl =>
            (AnalyticAt.comp (g := fun p : P9Pt × ℂ => xk i l p.1 p.2 a) (f := Prod.snd)
              (hxk_holo i l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)) a (z₀, t₀)
                ⟨hz₀, ht₀⟩) analyticAt_snd).fun_mul (analyticAt_fst.pow l)
      have hXf0 : Xfull 0 z₀ t₀ = ft2RayPoint i z₀ t₀ := by
        funext a
        dsimp only [Xfull]
        rw [Finset.sum_range_succ']
        have hrest : ∑ l ∈ Finset.range (N + 1), xk i (l + 1) z₀ t₀ a * (0 : ℂ) ^ (l + 1) = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [zero_pow (Nat.succ_ne_zero l), mul_zero]
        rw [hrest, zero_add, pow_zero, mul_one]
        show ampTaylorCoeff (fun ε => R.lift.rayPoint ε i z₀ t₀ a) 0 = _
        simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
          iteratedDeriv_zero]
        exact congrFun (ft14_flat_ray_eq C d B R hGraph hCan hz₀ ht₀).1 a
      have hy0 : Xfull 0 z₀ t₀ ∈ ball (0 : MPt) r_pt := by
        rw [hXf0]; exact ft14_flat_ray_in_ball hfit hz₀ ht₀
      have hdXf : AnalyticAt ℂ (fun q : ℂ × (P9Pt × ℂ) => d q.1 (Xfull q.1 q.2.1 q.2.2))
          (0, (z₀, t₀)) :=
        AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2)
          (f := fun q : ℂ × (P9Pt × ℂ) => (q.1, Xfull q.1 q.2.1 q.2.2))
          (hDen _ hy0).1 (analyticAt_fst.prod hXfA)
      have hinv2 : AnalyticAt ℂ (fun q : ℂ × (P9Pt × ℂ) => (d q.1 (Xfull q.1 q.2.1 q.2.2))⁻¹ ^ 2)
          (0, (z₀, t₀)) := (hdXf.fun_inv (hDen _ hy0).2.1).pow 2
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hinv2.eventually_analyticAt
      have hAon : AnalyticOnNhd ℂ (fun q : ℂ × (P9Pt × ℂ) => (d q.1 (Xfull q.1 q.2.1 q.2.2))⁻¹ ^ 2)
          (ball (0 : ℂ) δ ×ˢ ball (z₀, t₀) δ) :=
        fun q hq => hball (by rw [← ball_prod_same]; exact hq)
      exact (C_6_amp_coeff_spatial_deriv (P9Pt × ℂ) (ball (z₀, t₀) δ) δ _ isOpen_ball hδ hAon).1
        k (z₀, t₀) (mem_ball_self hδ)
    refine ft14j_antideriv_holo (f0 := fun _ => (0 : ℂ)) (hchart_open i) hρ₀
      (fun _ _ => analyticAt_const) hα_holo (fun z hz => ?_) (fun z hz t ht => ?_)
    · have hF0 := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz
      have hα0_ev : (fun ε => sourceReadoutAffineOffset R ε i z 0) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
        hF0.mono fun ε hFε => by
          obtain ⟨-, -, hinit, -⟩ := hFε
          have hinit' : R.lift.fundamental ε i 0 z = 1 := hinit
          dsimp only
          unfold sourceReadoutAffineOffset generationAffineDisplacement
          change R.lift.fundamental ε i 0 z 0 1 / _ = 0
          rw [hinit']; simp
      have h0 := (ft14j_jetTrunc_congr (N + 1) hα0_ev).trans (ft14j_jetTrunc_zero (N + 1))
      exact (ft14j_jetTrunc_eq_zero_iff (N + 1) _).1 h0 k hk
    · have hev := ft14_fundamental_evolution_of_schouten_zero C d B R hGraph hDen hCan hP0 hz
      have hσA_t := (hev t ht).1
      have hσ0_ne := (hev 0 (mem_ball_self hρ₀)).2.1
      have hσt_ne := (hev t ht).2.1
      have hFA_t := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
        (by rw [hCan.2.2.1]; exact ht)).2.2.1 0 1
      have hσ0_1 : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z 0) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hev 0 (mem_ball_self hρ₀)).1
          (analyticAt_id.prod analyticAt_const)
      have hσ0A : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z 0) (0, t) :=
        AnalyticAt.comp (g := fun ε => sourceRayDensity R.lift ε i z 0) (f := Prod.fst) hσ0_1
          analyticAt_fst
      have hα2A : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2) (0, t) :=
        hFA_t.fun_div (hσ0A.fun_mul hσA_t) (mul_ne_zero hσ0_ne hσt_ne)
      obtain ⟨hAk, hder_eq⟩ := ft14j_ampTaylorCoeff_deriv_snd hα2A k
      have h15 := (hev t ht).2.2.2.2
      have hxp_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z t a) 0 := fun a =>
        AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a)
          (f := fun ε : ℂ => (ε, t))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
            (by rw [hCan.2.2.1]; exact ht)).1 a) (analyticAt_id.prod analyticAt_const)
      have hXf_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => Xfull ε z t a) 0 := fun a =>
        Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
          analyticAt_const.fun_mul (analyticAt_id.pow l)
      have hjet_X : jetTruncVec (N + 1) (fun ε => R.lift.rayPoint ε i z t) =
          jetTruncVec (N + 1) (fun ε => Xfull ε z t) := by
        funext a; exact (ft14j_jetTrunc_polySum (N + 1) _).symm
      have hxt_in := (ft14_flat_ray_eq C d B R hGraph hCan hz ht).2
      have hcomp_d := C_6_jet_multivariate_comp_inner Index (N + 1)
        (fun p : ℂ × MPt => (d p.1 p.2)⁻¹ ^ 2)
        (fun ε => R.lift.rayPoint ε i z t) (fun ε => Xfull ε z t)
        (AnalyticAt.pi hxp_eps) (AnalyticAt.pi hXf_eps)
        (((hDen _ hxt_in).1.fun_inv (hDen _ hxt_in).2.1).pow 2) hjet_X
      have hd_eq : (fun ε => (sourceRayDensity R.lift ε i z t)⁻¹ ^ 2) =
          fun ε => (d ε (R.lift.rayPoint ε i z t))⁻¹ ^ 2 := funext fun ε => by
        unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
      rw [hd_eq, hcomp_d] at h15
      have hval : deriv (fun s => αk i k z s) t = hα (z, t) :=
        hder_eq.trans ((ft14j_jetTrunc_eq_iff (N + 1) _ _).1 h15 k hk)
      rw [← hval]
      exact hAk.differentiableAt.hasDerivAt
  -- Step 4: Construct `α_hit` and verify joint analyticity + `(N + 1)`-jet agreement
  let α_hit : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε i j z =>
    ∑ k ∈ Finset.range (N + 2),
      ε ^ k * αk i k z (∑ m ∈ Finset.range (N + 2), τk i j m z * ε ^ m)
  refine ⟨α_hit, ?_, ?_⟩
  · intro i j z hz
    have hz_ch : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hz
    have hτsumA : AnalyticAt ℂ (fun v : ℂ × P9Pt =>
        ∑ m ∈ Finset.range (N + 2), τk i j m v.2 * v.1 ^ m) (0, z) :=
      Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun m hm =>
        (AnalyticAt.comp (g := τk i j m) (f := Prod.snd)
          (hτk_holo i j m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)) z hz) analyticAt_snd).fun_mul
          (analyticAt_fst.pow m)
    have hτsum0 : (∑ m ∈ Finset.range (N + 2), τk i j m z * (0 : ℂ) ^ m) = ft2HitTime i j z := by
      rw [Finset.sum_range_succ']
      have hrest : ∑ m ∈ Finset.range (N + 1), τk i j (m + 1) z * (0 : ℂ) ^ (m + 1) = 0 :=
        Finset.sum_eq_zero fun m _ => by rw [zero_pow (Nat.succ_ne_zero m), mul_zero]
      rw [hrest, zero_add, pow_zero, mul_one]
      show ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z) 0 = _
      simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        iteratedDeriv_zero]
      exact hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
    have hhit_in : (∑ m ∈ Finset.range (N + 2), τk i j m z * (0 : ℂ) ^ m) ∈ ball (0 : ℂ) ρ₀ := by
      rw [hτsum0, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
    exact Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun k hk =>
      (analyticAt_fst.pow k).fun_mul
        (AnalyticAt.comp (g := fun p : P9Pt × ℂ => αk i k p.1 p.2)
          (f := fun v : ℂ × P9Pt => (v.2, ∑ m ∈ Finset.range (N + 2), τk i j m v.2 * v.1 ^ m))
          (hαk_holo i k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) (z, _) ⟨hz_ch, hhit_in⟩)
          (analyticAt_snd.prod hτsumA))
  · intro i j z hz
    have hz_ch : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hz
    have hτA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
    have hτ0 : R.lift.hitTime 0 i j z = ft2HitTime i j z :=
      hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
    have hτ0_in : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
      rw [hτ0, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
    let αpoly : ℂ × ℂ → ℂ := fun p => ∑ k ∈ Finset.range (N + 2), p.1 ^ k * αk i k z p.2
    have hαpolyA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ αpoly (0, s) := fun s hs =>
      Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun k hk =>
        (analyticAt_fst.pow k).fun_mul
          (AnalyticAt.comp (g := fun q : P9Pt × ℂ => αk i k q.1 q.2)
            (f := fun p : ℂ × ℂ => (z, p.2))
            (hαk_holo i k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) (z, s) ⟨hz_ch, hs⟩)
            (analyticAt_const.prod analyticAt_snd))
    have hev := ft14_fundamental_evolution_of_schouten_zero C d B R hGraph hDen hCan hP0 hz_ch
    have hσ0_1 : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z 0) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (hev 0 (mem_ball_self hρ₀)).1
        (analyticAt_id.prod analyticAt_const)
    have hα2A : ∀ s ∈ ball (0 : ℂ) ρ₀,
        AnalyticAt ℂ (fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2) (0, s) := fun s hs =>
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) s
        (by rw [hCan.2.2.1]; exact hs)).2.2.1 0 1).fun_div
        ((AnalyticAt.comp (g := fun ε => sourceRayDensity R.lift ε i z 0) (f := Prod.fst) hσ0_1
          analyticAt_fst).fun_mul (hev s hs).1)
        (mul_ne_zero (hev 0 (mem_ball_self hρ₀)).2.1 (hev s hs).2.1)
    have hdiff0 : ∀ s ∈ ball (0 : ℂ) ρ₀,
        jetTrunc (N + 1) (fun ε => sourceReadoutAffineOffset R ε i z s - αpoly (ε, s)) = 0 := by
      intro s hs
      have h1 : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε i z s) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2)
          (f := fun ε : ℂ => (ε, s)) (hα2A s hs) (analyticAt_id.prod analyticAt_const)
      have h2 : AnalyticAt ℂ (fun ε => αpoly (ε, s)) 0 :=
        AnalyticAt.comp (g := αpoly) (f := fun ε : ℂ => (ε, s)) (hαpolyA s hs)
          (analyticAt_id.prod analyticAt_const)
      have e : (fun ε => αpoly (ε, s)) = fun ε => ∑ k ∈ Finset.range (N + 2), αk i k z s * ε ^ k :=
        funext fun ε => Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [ft14j_jetTrunc_sub (N + 1) h1 h2, e, ft14j_jetTrunc_polySum (N + 1), sub_self]
    have hstep1 : jetTrunc (N + 1) (fun ε => αpoly (ε, R.lift.hitTime ε i j z)) =
        jetTrunc (N + 1) (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z)) := by
      have h0 := ft14j_jetTrunc_comp_zero_scalar (N + 1)
        (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 i z p.2 - αpoly p)
        (fun ε => R.lift.hitTime ε i j z)
        ((hα2A _ hτ0_in).fun_sub (hαpolyA _ hτ0_in)) hτA
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) hdiff0)
      have h1 : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z)) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2)
          (f := fun ε => (ε, R.lift.hitTime ε i j z)) (hα2A _ hτ0_in) (analyticAt_id.prod hτA)
      have h2 : AnalyticAt ℂ (fun ε => αpoly (ε, R.lift.hitTime ε i j z)) 0 :=
        AnalyticAt.comp (g := αpoly) (f := fun ε => (ε, R.lift.hitTime ε i j z))
          (hαpolyA _ hτ0_in) (analyticAt_id.prod hτA)
      rw [ft14j_jetTrunc_sub (N + 1) h1 h2] at h0
      exact (sub_eq_zero.1 h0).symm
    let τpoly : ℂ → ℂ := fun ε => ∑ m ∈ Finset.range (N + 2), τk i j m z * ε ^ m
    have hτpolyA : AnalyticAt ℂ τpoly 0 :=
      Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun m _ =>
        analyticAt_const.fun_mul (analyticAt_id.pow m)
    have hjet_τ : jetTruncVec (N + 1) (fun ε (_ : Fin 1) => τpoly ε) =
        jetTruncVec (N + 1) (fun ε (_ : Fin 1) => R.lift.hitTime ε i j z) := by
      funext _; exact ft14j_jetTrunc_polySum (N + 1) _
    have hτp0 : τpoly 0 = R.lift.hitTime 0 i j z := by
      have hr := congrArg (residue (N + 1)) (congrFun hjet_τ 0)
      change residue (N + 1) (jetTrunc (N + 1) τpoly) =
        residue (N + 1) (jetTrunc (N + 1) (fun ε => R.lift.hitTime ε i j z)) at hr
      rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    have hstep2 : jetTrunc (N + 1) (fun ε => α_hit ε i j z) =
        jetTrunc (N + 1) (fun ε => αpoly (ε, R.lift.hitTime ε i j z)) := by
      have hα1A : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => αpoly (q.1, q.2 0))
          (0, fun _ => τpoly 0) :=
        AnalyticAt.comp (g := αpoly) (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0))
          (by rw [hτp0]; exact hαpolyA _ hτ0_in)
          (analyticAt_fst.prod
            (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
              ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _)
              analyticAt_snd))
      exact C_6_jet_multivariate_comp_inner (Fin 1) (N + 1)
        (fun q : ℂ × (Fin 1 → ℂ) => αpoly (q.1, q.2 0))
        (fun ε _ => τpoly ε) (fun ε _ => R.lift.hitTime ε i j z)
        (AnalyticAt.pi fun _ => hτpolyA) (AnalyticAt.pi fun _ => hτA) hα1A hjet_τ
    exact hstep2.trans hstep1



private theorem ft14ta_tractor_pair (Λ ε : ℂ) (u : Fin 6 → ℂ) :
    bundleForm ft14TractorH (ft14TractorI Λ ε) u = u 1 - ((ε * Λ) / 6) * u 0 := by
  simp only [bundleForm, ft14TractorH, ft14TractorI, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  ring


private theorem ft14ta_tractor_pair_Y (Λ ε : ℂ) :
    bundleForm ft14TractorH (ft14TractorI Λ ε) ft14TractorY = 1 := by
  rw [ft14ta_tractor_pair]
  simp [ft14TractorY]


private theorem ft14ta_tractor_pair_T (Λ ε : ℂ) :
    bundleForm ft14TractorH (ft14TractorI Λ ε) ft14TractorT = 0 := by
  rw [ft14ta_tractor_pair]
  simp [ft14TractorT]


private theorem ft14ta_tractor_pair_I (Λ ε : ℂ) :
    bundleForm ft14TractorH (ft14TractorI Λ ε) (ft14TractorI Λ ε) = -(ε * Λ) / 3 := by
  rw [ft14ta_tractor_pair]
  simp [ft14TractorI]
  ring


private theorem ft14ta_tractor_G_T (c α : ℂ) (q : Fin 6) :
    (ft14TractorG c α).mulVec ft14TractorT q = c⁻¹ * ft14TractorT q := by
  fin_cases q <;>
    simp [ft14TractorG, ft14TractorT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]


private theorem ft14ta_tractorBundle_analytic {M : ℕ} (C : GenerationStage M) (Λ : ℂ)
    (c α_hit : ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (hc : ∀ i j, ∀ z ∈ C.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c v.1 i j v.2) (0, z) ∧ c 0 i j z ≠ 0)
    (hα : ∀ i j, ∀ z ∈ C.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => α_hit v.1 i j v.2) (0, z)) :
    FT14LightBundleAnalytic C (ft14TractorBundle Λ c α_hit) := by
  refine ⟨fun i j z hz => ⟨(hc i j z hz).1, fun q r => ?_⟩, fun i z _ q => ?_⟩
  · have hci : AnalyticAt ℂ (fun v : ℂ × P9Pt => (c v.1 i j v.2)⁻¹) (0, z) :=
      (hc i j z hz).1.fun_inv (hc i j z hz).2
    have h1 : AnalyticAt ℂ (fun v : ℂ × P9Pt =>
        if q = r then (if q = 2 then (c v.1 i j v.2)⁻¹ else (1 : ℂ)) else 0) (0, z) := by
      split_ifs <;> first | exact hci | exact analyticAt_const
    have h2 : AnalyticAt ℂ (fun v : ℂ × P9Pt =>
        if q = 2 ∧ r = 1 then α_hit v.1 i j v.2 * (c v.1 i j v.2)⁻¹ else 0) (0, z) := by
      split_ifs <;> first | exact (hα i j z hz).fun_mul hci | exact analyticAt_const
    exact h1.fun_sub h2
  · refine ⟨fun _ => analyticAt_const, ?_, analyticAt_const, analyticAt_const⟩
    fin_cases q
    · exact analyticAt_const
    · exact ((analyticAt_fst.fun_mul analyticAt_const).fun_neg).div_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const


private theorem ft14_lightRebundle_readout {M : ℕ} (C : GenerationStage M)
    (R₀ : SourceStageReadout) (B : FT14LightRawBundle)
    (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt)
    (hSR : IsSourceStageReadout C R₀) (hAn : IsAnalyticSourceReadout C R₀)
    (hφ : ∀ ε i j z, (match R₀.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z) =
      φ ε i j z)
    (hBun : FT14LightBundleAnalytic C B) :
    let R := ft14LightRebundle B φ R₀
    IsSourceStageReadout C R ∧ IsAnalyticSourceReadout C R := by
  intro R
  have hφ_fun : ∀ ε i j,
      (match R₀.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j) = φ ε i j :=
    fun ε i j => funext fun z => hφ ε i j z
  have hBase_eq : ∀ i, readoutRayBase C R i = readoutRayBase C R₀ i := by
    intro i
    unfold readoutRayBase
    congr 1
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine exists_congr fun j => exists_congr fun z => and_congr_right fun _ => ?_
    have h0 := hφ 0 j i z
    rcases hR0 : R₀.lift.raw 0 with ⟨_, _, ψ₀, _, _, _, _, _, _, _, _⟩
    rw [hR0] at h0
    have h0' : ψ₀ j i z = φ 0 j i z := h0
    change w = φ 0 j i z ↔
      w = (match R₀.lift.raw 0 with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ j i z)
    rw [hR0]
    exact iff_of_eq (by change (w = φ 0 j i z) = (w = ψ₀ j i z); rw [h0'])
  obtain ⟨hr, hd, hInc, hAnRaw, hPt⟩ := hSR
  obtain ⟨hG, hNine, hAct, hDen, hCauchy, hRay⟩ := hInc
  obtain ⟨hAnG, hAnProj, hAnAux, hAnRay, hAnBase, hAnOv, -⟩ := hAn
  refine ⟨⟨hr, hd, ⟨hG, hNine, ?_, hDen, hCauchy, ?_⟩, hAnRaw, ?_⟩,
    ⟨hAnG, ?_, hAnAux, hAnRay, ?_, ?_, hBun.2⟩⟩
  · intro i j x hx q hq hov m
    have h := hAct i j x hx q hq hov m
    have eL : (fun ε => match R.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j (k5Jet1 (R.lift.graph ε i x) q) m) =
        fun ε => match R₀.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j (k5Jet1 (R.lift.graph ε i x) q) m :=
      funext fun ε => by
        have h0 := hφ ε i j (k5Jet1 (R.lift.graph ε i x) q)
        rcases hR0 : R₀.lift.raw ε with ⟨_, _, ψ₀, _, _, _, _, _, _, _, _⟩
        rw [hR0] at h0
        have h0' : ψ₀ i j (k5Jet1 (R.lift.graph ε i x) q) =
            φ ε i j (k5Jet1 (R.lift.graph ε i x) q) := h0
        show φ ε i j (k5Jet1 (R.lift.graph ε i x) q) m =
          ψ₀ i j (k5Jet1 (R.lift.graph ε i x) q) m
        rw [h0']
    have eR : (fun ε => match R.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) =>
            k5Jet1 (R.lift.graph ε j x) (k5DirProj (ψ i j) (R.lift.graph ε i x) q) m) =
        fun ε => match R₀.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) =>
            k5Jet1 (R.lift.graph ε j x) (k5DirProj (ψ i j) (R.lift.graph ε i x) q) m :=
      funext fun ε => by
        have h1 := hφ_fun ε i j
        rcases hR0 : R₀.lift.raw ε with ⟨_, _, ψ₀, _, _, _, _, _, _, _, _⟩
        rw [hR0] at h1
        have h1' : ψ₀ i j = φ ε i j := h1
        show k5Jet1 (R.lift.graph ε j x) (k5DirProj (φ ε i j) (R.lift.graph ε i x) q) m =
          k5Jet1 (R.lift.graph ε j x) (k5DirProj (ψ₀ i j) (R.lift.graph ε i x) q) m
        rw [h1']
    rw [eL, eR]
    exact h
  · intro i j z hz
    obtain ⟨ht0, hpre, hinc, hvel, hland, hfund⟩ := hRay i j z hz
    refine ⟨ht0, hpre, hinc, hvel, fun b => ?_, hfund⟩
    have eR : (fun ε => match R.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => R.lift.rayPoint ε j (ψ i j z) 0 b) =
        fun ε => match R₀.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => R.lift.rayPoint ε j (ψ i j z) 0 b :=
      funext fun ε => by
        have h0 := hφ ε i j z
        rcases hR0 : R₀.lift.raw ε with ⟨_, _, ψ₀, _, _, _, _, _, _, _, _⟩
        rw [hR0] at h0
        have h0' : ψ₀ i j z = φ ε i j z := h0
        show R₀.lift.rayPoint ε j (φ ε i j z) 0 b = R₀.lift.rayPoint ε j (ψ₀ i j z) 0 b
        rw [h0']
    rw [eR]
    exact hland b
  · intro i j z hz q
    have h := hPt i j z hz q
    have ep : (fun p : ℂ × P9Pt => match R.lift.raw p.1 with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j p.2 q) =
        fun p : ℂ × P9Pt => match R₀.lift.raw p.1 with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j p.2 q :=
      funext fun p => by
        have h0 := hφ p.1 i j p.2
        rcases hR0 : R₀.lift.raw p.1 with ⟨_, _, ψ₀, _, _, _, _, _, _, _, _⟩
        rw [hR0] at h0
        have h0' : ψ₀ i j p.2 = φ p.1 i j p.2 := h0
        show φ p.1 i j p.2 q = ψ₀ i j p.2 q
        rw [h0']
    have ep' : (fun ε : ℂ => match R.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z q) =
        fun ε : ℂ => match R₀.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z q :=
      funext fun ε => congrFun ep (ε, z)
    refine ⟨?_, ?_⟩
    · rw [ep]; exact h.1
    · rw [ep']; exact h.2
  · intro i j x hx q hq hov
    have h := hAnProj i j x hx q hq hov
    have h1 := hφ_fun 0 i j
    rcases hR0 : R₀.lift.raw 0 with ⟨_, _, ψ₀, _, _, _, _, _, _, _, _⟩
    rw [hR0] at h h1
    have h1' : ψ₀ i j = φ 0 i j := h1
    have h' : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R₀.lift.graph v.1 j v.2.1 v.2.2)
        (0, x, k5DirProj (ψ₀ i j) (R₀.lift.graph 0 i x) q) := h
    rw [h1'] at h'
    exact h'
  · intro i z hz
    rw [hBase_eq i] at hz
    exact hAnBase i z hz
  · intro i j z hz
    exact ⟨(hAnOv i j z hz).1, (hBun.1 i j z hz).1, (hBun.1 i j z hz).2⟩


private theorem ft14_stepTractorAffine_of_schouten_zero [TractorHyp T_5_1_flat_transition_analytic_at] [TractorHyp T_5_jet_coeff_basic] [TractorHyp T_6_amp_coeff_spatial_deriv] [TractorHyp T_6_jet_coeff_trunc_formula] [TractorHyp T_6_jet_multivariate_comp_inner] [TractorHyp T_6_jet_trunc_residue] [TractorHyp T_5_ft14_step_jet_calculus_v1] [TractorHyp T_5_ft14_step_optical_ode_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d : ℂ → MPt → ℂ)
    (R_base : SourceStageReadout)
    (c : ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp next r_pt d)
    (hCan : FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R_base.lift.rawMetric ε) x b c') = 0)
    (hc : ∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c v.1 i j v.2) (0, z) ∧ c 0 i j z ≠ 0) :
    ∃ B_next : FT14LightRawBundle,
      B_next.c = c ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsSourceSelectedTractor Λ nextC R_next ∧
      IsSourceAffineOverlap nextC R_next := by
  obtain ⟨α_hit, hα_ana, hα_jet⟩ :=
    ft14ta_exists_analytic_hit_offset next d ft14LightConstBundle R_base hP hGraph hDen hCan hP0
  let B_next : FT14LightRawBundle := ft14TractorBundle Λ c α_hit
  have hBun : FT14LightBundleAnalytic next B_next :=
    ft14ta_tractorBundle_analytic next Λ c α_hit hc hα_ana
  let R_next : SourceStageReadout := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
  let nextC : GenerationStage (N + 1) :=
    { next with
      cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
  have hφ_base : ∀ ε i j z,
      (match R_base.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z) =
        ft4PolyTransition next.point ε i j z := by
    intro ε i j z
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
  have hReb := ft14_lightRebundle_readout nextC R_base B_next (ft4PolyTransition next.point)
    hCan.2.2.2.2.2.2.2.2.2.1 hCan.2.2.2.2.2.2.2.2.2.2.1 hφ_base hBun
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  -- Proof of `IsSourceSelectedTractor Λ nextC R_next`
  have hTr : IsSourceSelectedTractor Λ nextC R_next := by
    intro i z hz
    have hev := ft14_fundamental_evolution_of_schouten_zero next d ft14LightConstBundle R_base
      hGraph hDen hCan hP0 hz
    have hFode_ev := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz
    have hdom : R_next.rayDomain i z = ball (0 : ℂ) ρ₀ := congrFun (congrFun hCan.2.2.1 i) z
    have hα0_ev : (fun ε => sourceReadoutAffineOffset R_next ε i z 0) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
      hFode_ev.mono fun ε hFε => by
        obtain ⟨-, -, hinit, -⟩ := hFε
        have hinit' : R_base.lift.fundamental ε i 0 z = 1 := hinit
        dsimp only
        unfold sourceReadoutAffineOffset generationAffineDisplacement
        change R_base.lift.fundamental ε i 0 z 0 1 / _ = 0
        rw [hinit']; simp
    have hpair_aux : ∀ ε s,
        bundleForm ft14TractorH (ft14TractorI Λ ε)
          (sourceRayDensity R_next.lift ε i z s • sourceReadoutPosition R_next ε i z s) =
        sourceRayDensity R_next.lift ε i z s := fun ε s => by
      rw [ft14ta_tractor_pair]
      show (sourceRayDensity R_next.lift ε i z s •
          (ft14TractorY + sourceReadoutAffineOffset R_next ε i z s • ft14TractorT)) 1 -
        ((ε * Λ) / 6) * (sourceRayDensity R_next.lift ε i z s •
          (ft14TractorY + sourceReadoutAffineOffset R_next ε i z s • ft14TractorT)) 0 = _
      simp [ft14TractorY, ft14TractorT]
    have hpair_pos : ∀ ε s,
        bundleForm ft14TractorH (ft14TractorI Λ ε) (sourceReadoutPosition R_next ε i z s) = 1 :=
      fun ε s => by
        rw [ft14ta_tractor_pair]
        show (ft14TractorY + sourceReadoutAffineOffset R_next ε i z s • ft14TractorT) 1 -
          ((ε * Λ) / 6) * (ft14TractorY + sourceReadoutAffineOffset R_next ε i z s • ft14TractorT) 0 = 1
        simp [ft14TractorY, ft14TractorT]
    let pairCLM : ℂ → (Fin 6 → ℂ) →L[ℂ] ℂ := fun ε =>
      (ContinuousLinearMap.proj (1 : Fin 6) : (Fin 6 → ℂ) →L[ℂ] ℂ) -
        ((ε * Λ) / 6) • (ContinuousLinearMap.proj (0 : Fin 6) : (Fin 6 → ℂ) →L[ℂ] ℂ)
    have hpair_clm : ∀ ε u, bundleForm ft14TractorH (ft14TractorI Λ ε) u = pairCLM ε u :=
      fun ε u => by rw [ft14ta_tractor_pair]; rfl
    have hdiff_pos_aux : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ᶠ ε in 𝓝 (0 : ℂ),
        DifferentiableAt ℂ (sourceReadoutPosition R_next ε i z) s ∧
        DifferentiableAt ℂ (fun u => sourceRayDensity R_next.lift ε i z u •
          sourceReadoutPosition R_next ε i z u) s := by
      intro s hs
      have hσA_s := (hev s hs).1
      have hσ0_ne := (hev 0 (mem_ball_self hρ₀)).2.1
      have hσs_ne := (hev s hs).2.1
      have hσ0A : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z 0) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity R_base.lift v.1 i z v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hev 0 (mem_ball_self hρ₀)).1
          (analyticAt_id.prod analyticAt_const)
      have hσsA : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z s) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity R_base.lift v.1 i z v.2)
          (f := fun ε : ℂ => (ε, s)) hσA_s (analyticAt_id.prod analyticAt_const)
      have hσd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (sourceRayDensity R_base.lift ε i z) s :=
        ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
          hσA_s.eventually_analyticAt).mono fun ε hε =>
          (AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity R_base.lift v.1 i z v.2)
            (f := fun u : ℂ => (ε, u)) hε (analyticAt_const.prod analyticAt_id)).differentiableAt
      filter_upwards [hFode_ev, hσd_ev, hσ0A.continuousAt.eventually_ne hσ0_ne,
        hσsA.continuousAt.eventually_ne hσs_ne] with ε hFε hσd h0ne hsne
      obtain ⟨-, -, -, hode⟩ := hFε
      have hαd : DifferentiableAt ℂ (sourceReadoutAffineOffset R_next ε i z) s :=
        ((hode s hs 1).1.differentiableAt).div
          ((differentiableAt_const (sourceRayDensity R_base.lift ε i z 0)).mul hσd)
          (mul_ne_zero h0ne hsne)
      have hposd : DifferentiableAt ℂ (sourceReadoutPosition R_next ε i z) s := by
        show DifferentiableAt ℂ (fun u => ft14TractorY +
          sourceReadoutAffineOffset R_next ε i z u • ft14TractorT) s
        exact (differentiableAt_const ft14TractorY).add
          (hαd.smul (differentiableAt_const ft14TractorT))
      exact ⟨hposd, hσd.smul hposd⟩
    have hpair_daux : ∀ s ∈ ball (0 : ℂ) ρ₀,
        (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε)
          (deriv (fun u => sourceRayDensity R_next.lift ε i z u •
            sourceReadoutPosition R_next ε i z u) s)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (sourceRayDensity R_next.lift ε i z) s := by
      intro s hs
      refine (hdiff_pos_aux s hs).mono fun ε hε => ?_
      obtain ⟨_, hauxd⟩ := hε
      dsimp only
      rw [hpair_clm ε]
      have hcomp := (pairCLM ε).hasFDerivAt.comp_hasDerivAt s hauxd.hasDerivAt
      have heq : (fun u => pairCLM ε (sourceRayDensity R_next.lift ε i z u •
          sourceReadoutPosition R_next ε i z u)) = sourceRayDensity R_next.lift ε i z :=
        funext fun u => (hpair_clm ε _).symm.trans (hpair_aux ε u)
      have h1 := hcomp.deriv
      change deriv (fun u => pairCLM ε (sourceRayDensity R_next.lift ε i z u •
        sourceReadoutPosition R_next ε i z u)) s = _ at h1
      rw [heq] at h1
      exact h1.symm
    have hpair_dpos : ∀ s ∈ ball (0 : ℂ) ρ₀,
        (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε)
          (deriv (sourceReadoutPosition R_next ε i z) s)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      intro s hs
      refine (hdiff_pos_aux s hs).mono fun ε hε => ?_
      obtain ⟨hposd, _⟩ := hε
      dsimp only
      rw [hpair_clm ε]
      have hcomp := (pairCLM ε).hasFDerivAt.comp_hasDerivAt s hposd.hasDerivAt
      have heq : (fun u => pairCLM ε (sourceReadoutPosition R_next ε i z u)) = fun _ => (1 : ℂ) :=
        funext fun u => (hpair_clm ε _).symm.trans (hpair_pos ε u)
      have h1 := hcomp.deriv
      change deriv (fun u => pairCLM ε (sourceReadoutPosition R_next ε i z u)) s = _ at h1
      rw [heq, deriv_const] at h1
      exact h1.symm
    rw [hdom]
    refine ⟨isOpen_ball, (convex_ball (0 : ℂ) ρ₀).isPreconnected, mem_ball_self hρ₀,
      (ft14j_jetTrunc_congr (N + 1) hα0_ev).trans (ft14j_jetTrunc_zero (N + 1)), ?_, ?_, ?_,
      ?_, ?_, fun t ht => ?_⟩
    · show jetTrunc (N + 1) (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε) ft14TractorY) = 1
      simp_rw [ft14ta_tractor_pair_Y]
      exact ft14j_jetTrunc_one (N + 1)
    · show jetTrunc (N + 1) (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε) ft14TractorT) = 0
      simp_rw [ft14ta_tractor_pair_T]
      exact ft14j_jetTrunc_zero (N + 1)
    · show jetTrunc (N + 1) (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε) (ft14TractorI Λ ε)) =
        jetTrunc (N + 1) (fun ε => -(ε * Λ) / 3)
      simp_rw [ft14ta_tractor_pair_I]
    · show jetTrunc (N + 1) (fun ε => sourceRayDensity R_next.lift ε i z 0) =
        jetTrunc (N + 1) (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε)
          (sourceRayDensity R_next.lift ε i z 0 • sourceReadoutPosition R_next ε i z 0))
      simp_rw [hpair_aux]
    · show jetTrunc (N + 1) (fun ε => deriv (sourceRayDensity R_next.lift ε i z) 0) =
        jetTrunc (N + 1) (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε)
          (deriv (fun u => sourceRayDensity R_next.lift ε i z u •
            sourceReadoutPosition R_next ε i z u) 0))
      exact (ft14j_jetTrunc_congr (N + 1) (hpair_daux 0 (mem_ball_self hρ₀))).symm
    · have hF_an := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
        (by rw [hCan.2.2.1]; exact ht)).2.2.1
      refine ⟨(hev t ht).1, hF_an, (hev t ht).2.1, (hev t ht).2.2.1, (hev t ht).2.2.2.1,
        (hev t ht).2.2.2.2, ?_, ?_, ?_⟩
      · show jetTrunc (N + 1) (fun ε => bundleForm ft14TractorH (ft14TractorI Λ ε)
            (sourceRayDensity R_next.lift ε i z t • sourceReadoutPosition R_next ε i z t)) =
          jetTrunc (N + 1) (fun ε => sourceRayDensity R_next.lift ε i z t)
        simp_rw [hpair_aux]
      · exact ft14j_jetTrunc_congr (N + 1) (hpair_daux t ht)
      · exact (ft14j_jetTrunc_congr (N + 1) (hpair_dpos t ht)).trans (ft14j_jetTrunc_zero (N + 1))
  -- Proof of `IsSourceAffineOverlap nextC R_next`
  have hAff : IsSourceAffineOverlap nextC R_next := by
    intro i j z hz
    have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
    have hev := ft14_fundamental_evolution_of_schouten_zero next d ft14LightConstBundle R_base
      hGraph hDen hCan hP0 hz_ch
    have hτA : AnalyticAt ℂ (fun ε => R_base.lift.hitTime ε i j z) 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
    have hτ0 : R_base.lift.hitTime 0 i j z = ft2HitTime i j z :=
      hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
    have hτ0_in : R_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
      rw [hτ0, mem_ball_zero_iff]; exact hGraph.2.2.2.2.2.2.2.2.2.2.2 i j z hz
    have hx_hit_in : R_base.lift.rayPoint 0 i z (R_base.lift.hitTime 0 i j z) ∈ ball (0 : MPt) r_pt :=
      (ft14_flat_ray_eq next d ft14LightConstBundle R_base hGraph hCan hz_ch hτ0_in).2
    have hφA : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0 :=
      AnalyticAt.pi fun q => by
        have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz q
        rw [hCan.2.2.2.2.2.2.2.1] at hpt
        exact AnalyticAt.comp (g := fun p : ℂ × P9Pt => ft4PolyTransition next.point p.1 i j p.2 q)
          (f := fun ε : ℂ => (ε, z)) hpt.1 (analyticAt_id.prod analyticAt_const)
    have hw_base : ft4PolyTransition next.point 0 i j z ∈ readoutRayBase next R_base j := by
      right; rw [Set.mem_iUnion]; refine ⟨i, ?_⟩
      show ∃ w ∈ next.overlap i j, ft4PolyTransition next.point 0 i j z =
        match R_base.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
      refine ⟨z, hz, ?_⟩
      simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
    have hY1A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε i z (R_base.lift.hitTime ε i j z)) 0 :=
      AnalyticAt.pi fun b =>
        AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2 b)
          (f := fun ε => (ε, R_base.lift.hitTime ε i j z))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
            (by rw [hCan.2.2.1]; exact hτ0_in)).1 b) (analyticAt_id.prod hτA)
    have hY2A : AnalyticAt ℂ
        (fun ε => R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) 0 :=
      AnalyticAt.pi fun b =>
        AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R_base.lift.rayPoint v.1 j v.2.1 v.2.2 b)
          (f := fun ε => (ε, ft4PolyTransition next.point ε i j z, (0 : ℂ)))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 b)
          (analyticAt_id.prod (hφA.prod analyticAt_const))
    have hjet_land : jetTruncVec (N + 1) (fun ε => R_base.lift.rayPoint ε i z (R_base.lift.hitTime ε i j z)) =
        jetTruncVec (N + 1) (fun ε => R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) := by
      funext b
      have hl := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 b
      rw [hCan.2.2.2.2.2.2.2.1] at hl
      exact hl
    have hd_land : jetTrunc (N + 1) (fun ε => sourceRayDensity R_next.lift ε j
          (ft4PolyTransition next.point ε i j z) 0) =
        jetTrunc (N + 1) (fun ε => sourceRayDensity R_base.lift ε i z (R_base.lift.hitTime ε i j z)) := by
      have e1 : (fun ε => sourceRayDensity R_next.lift ε j (ft4PolyTransition next.point ε i j z) 0) =
          fun ε => d ε (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) :=
        funext fun ε => by
          change R_base.lift.density ε (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) = _
          rw [hCan.2.2.2.2.1]
      have e2 : (fun ε => sourceRayDensity R_base.lift ε i z (R_base.lift.hitTime ε i j z)) =
          fun ε => d ε (R_base.lift.rayPoint ε i z (R_base.lift.hitTime ε i j z)) :=
        funext fun ε => by unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
      rw [e1, e2]
      exact (C_6_jet_multivariate_comp_inner Index (N + 1) (fun p : ℂ × MPt => d p.1 p.2)
        _ _ hY1A hY2A (hDen _ hx_hit_in).1 hjet_land).symm
    have hσ0A : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z 0) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity R_base.lift v.1 i z v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (hev 0 (mem_ball_self hρ₀)).1
        (analyticAt_id.prod analyticAt_const)
    have hσ0_ne : sourceRayDensity R_base.lift 0 i z 0 ≠ 0 := (hev 0 (mem_ball_self hρ₀)).2.1
    have hσhit_A : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z (R_base.lift.hitTime ε i j z)) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity R_base.lift v.1 i z v.2)
        (f := fun ε => (ε, R_base.lift.hitTime ε i j z)) (hev _ hτ0_in).1 (analyticAt_id.prod hτA)
    have hσhit_ne : sourceRayDensity R_base.lift 0 i z (R_base.lift.hitTime 0 i j z) ≠ 0 :=
      (hev _ hτ0_in).2.1
    have hσtgt_A : AnalyticAt ℂ
        (fun ε => sourceRayDensity R_next.lift ε j (ft4PolyTransition next.point ε i j z) 0) 0 := by
      have e1 : (fun ε => sourceRayDensity R_next.lift ε j (ft4PolyTransition next.point ε i j z) 0) =
          fun ε => d ε (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) :=
        funext fun ε => by
          change R_base.lift.density ε (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) = _
          rw [hCan.2.2.2.2.1]
      rw [e1]
      have hpt0 : R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 =
          R_base.lift.rayPoint 0 i z (R_base.lift.hitTime 0 i j z) := by
        funext b
        have hr := congrArg (residue (N + 1)) (congrFun hjet_land b)
        change residue (N + 1) (jetTrunc (N + 1)
            (fun ε => R_base.lift.rayPoint ε i z (R_base.lift.hitTime ε i j z) b)) =
          residue (N + 1) (jetTrunc (N + 1)
            (fun ε => R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0 b)) at hr
        rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
        exact hr.symm
      rw [← hpt0] at hx_hit_in
      exact AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2)
        (f := fun ε => (ε, R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0))
        (hDen _ hx_hit_in).1 (analyticAt_id.prod hY2A)
    have hσtgt_ne : sourceRayDensity R_next.lift 0 j (ft4PolyTransition next.point 0 i j z) 0 ≠ 0 := by
      have hr := congrArg (residue (N + 1)) hd_land
      rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
      rw [hr]; exact hσhit_ne
    have hFhit_A : AnalyticAt ℂ (fun ε => R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z 0 1) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.fundamental v.1 i v.2 z 0 1)
        (f := fun ε => (ε, R_base.lift.hitTime ε i j z))
        ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
          (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 0 1) (analyticAt_id.prod hτA)
    refine ⟨?_, fun q => ⟨?_, ?_⟩⟩
    · show jetTrunc (N + 1) (fun ε => R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z 0 1 /
          (sourceRayDensity R_base.lift ε i z 0 *
            sourceRayDensity R_next.lift ε j (ft4PolyTransition next.point ε i j z) 0)) =
        jetTrunc (N + 1) (fun ε => R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z 0 1 /
          (sourceRayDensity R_base.lift ε i z 0 *
            sourceRayDensity R_base.lift ε i z (R_base.lift.hitTime ε i j z)))
      rw [ft14j_jetTrunc_div (N + 1) hFhit_A (hσ0A.fun_mul hσtgt_A) (mul_ne_zero hσ0_ne hσtgt_ne),
        ft14j_jetTrunc_div (N + 1) hFhit_A (hσ0A.fun_mul hσhit_A) (mul_ne_zero hσ0_ne hσhit_ne)]
      congr 1
      refine ft14j_jetTrunc_inv_congr (N + 1) (hσ0A.fun_mul hσtgt_A) (hσ0A.fun_mul hσhit_A)
        (mul_ne_zero hσ0_ne hσtgt_ne) ?_
      rw [ft14j_jetTrunc_mul (N + 1) hσ0A hσtgt_A, ft14j_jetTrunc_mul (N + 1) hσ0A hσhit_A,
        hd_land]
    · show jetTrunc (N + 1) (fun ε =>
          ((ft14TractorG (c ε i j z) (α_hit ε i j z)).mulVec
            (ft14TractorY + sourceReadoutAffineOffset R_base ε i z (R_base.lift.hitTime ε i j z) •
              ft14TractorT)) q) =
        jetTrunc (N + 1) (fun _ => ft14TractorY q)
      have hcA : AnalyticAt ℂ (fun ε => (c ε i j z)⁻¹) 0 :=
        (AnalyticAt.comp (g := fun v : ℂ × P9Pt => c v.1 i j v.2) (f := fun ε : ℂ => (ε, z))
          (hc i j z hz).1 (analyticAt_id.prod analyticAt_const)).fun_inv (hc i j z hz).2
      have hαhA : AnalyticAt ℂ (fun ε => α_hit ε i j z) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × P9Pt => α_hit v.1 i j v.2) (f := fun ε : ℂ => (ε, z))
          (hα_ana i j z hz) (analyticAt_id.prod analyticAt_const)
      have hαrA : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R_base ε i z
          (R_base.lift.hitTime ε i j z)) 0 :=
        hFhit_A.fun_div (hσ0A.fun_mul hσhit_A) (mul_ne_zero hσ0_ne hσhit_ne)
      fin_cases q
      · simp [ft14TractorG, ft14TractorY, ft14TractorT, Matrix.mulVec, dotProduct]
      · simp [ft14TractorG, ft14TractorY, ft14TractorT, Matrix.mulVec, dotProduct]
      · have eL : (fun ε => ((ft14TractorG (c ε i j z) (α_hit ε i j z)).mulVec
            (ft14TractorY + sourceReadoutAffineOffset R_base ε i z (R_base.lift.hitTime ε i j z) •
              ft14TractorT)) 2) =
            fun ε => (c ε i j z)⁻¹ *
              (sourceReadoutAffineOffset R_base ε i z (R_base.lift.hitTime ε i j z) -
                α_hit ε i j z) := funext fun ε => by
          simp [ft14TractorG, ft14TractorY, ft14TractorT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
          ring
        have eR : (fun _ : ℂ => ft14TractorY 2) = fun _ => (0 : ℂ) := funext fun _ => by
          simp [ft14TractorY]
        change jetTrunc (N + 1) (fun ε => ((ft14TractorG (c ε i j z) (α_hit ε i j z)).mulVec
            (ft14TractorY + sourceReadoutAffineOffset R_base ε i z (R_base.lift.hitTime ε i j z) •
              ft14TractorT)) 2) = jetTrunc (N + 1) (fun _ => ft14TractorY 2)
        rw [eL, eR, ft14j_jetTrunc_mul (N + 1) hcA (hαrA.fun_sub hαhA),
          ft14j_jetTrunc_sub (N + 1) hαrA hαhA, hα_jet i j z hz, sub_self, mul_zero,
          ft14j_jetTrunc_zero]
      · simp [ft14TractorG, ft14TractorY, ft14TractorT, Matrix.mulVec, dotProduct]
      · simp [ft14TractorG, ft14TractorY, ft14TractorT, Matrix.mulVec, dotProduct]
      · simp [ft14TractorG, ft14TractorY, ft14TractorT, Matrix.mulVec, dotProduct]
    · show jetTrunc (N + 1) (fun ε => ((ft14TractorG (c ε i j z) (α_hit ε i j z)).mulVec ft14TractorT) q) =
        jetTrunc (N + 1) (fun ε => (c ε i j z)⁻¹ * ft14TractorT q)
      simp_rw [ft14ta_tractor_G_T]
  exact ⟨B_next, rfl, hBun, hReb.1, hReb.2, hTr, hAff⟩


private theorem ft14_stepTractorAffine [TractorHyp T_5_1_flat_transition_analytic_at] [TractorHyp T_5_jet_coeff_basic] [TractorHyp T_6_amp_coeff_spatial_deriv] [TractorHyp T_6_jet_coeff_trunc_formula] [TractorHyp T_6_jet_multivariate_comp_inner] [TractorHyp T_6_jet_trunc_residue] [TractorHyp T_5_ft14_step_jet_calculus_v1] [TractorHyp T_5_ft14_step_optical_ode_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d : ℂ → MPt → ℂ)
    (R_base : SourceStageReadout)
    (c : ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp next r_pt d)
    (hCan : FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base)
    (hRic : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R_base.lift.rawMetric ε) x b c') =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R_base.lift.rawMetric ε x b c'))
    (hc : ∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c v.1 i j v.2) (0, z) ∧ c 0 i j z ≠ 0) :
    ∃ B_next : FT14LightRawBundle,
      B_next.c = c ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsSourceSelectedTractor Λ nextC R_next ∧
      IsSourceAffineOverlap nextC R_next :=
  ft14_stepTractorAffine_of_schouten_zero Λ next d R_base c hP hGraph hDen hCan
    (ft14_schouten_zero_of_einstein_ball Λ next d ft14LightConstBundle R_base hDen hCan hRic) hc



@[expose] public section

theorem S_5_ft14_step_tractor_affine_v1_v1
    (h_jc : T_5_ft14_step_jet_calculus_v1)
    (h_ode : T_5_ft14_step_optical_ode_v1)
    (h_fta : T_5_1_flat_transition_analytic_at)
    (h_jcb : T_5_jet_coeff_basic)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_tf : T_6_jet_coeff_trunc_formula)
    (h_mci : T_6_jet_multivariate_comp_inner)
    (h_res : T_6_jet_trunc_residue) :
    T_5_ft14_step_tractor_affine_v1 := by
  have : TractorHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_jc⟩
  have : TractorHyp T_5_ft14_step_optical_ode_v1 := ⟨h_ode⟩
  have : TractorHyp T_5_1_flat_transition_analytic_at := ⟨h_fta⟩
  have : TractorHyp T_5_jet_coeff_basic := ⟨h_jcb⟩
  have : TractorHyp T_6_amp_coeff_spatial_deriv := ⟨h_amp⟩
  have : TractorHyp T_6_jet_coeff_trunc_formula := ⟨h_tf⟩
  have : TractorHyp T_6_jet_multivariate_comp_inner := ⟨h_mci⟩
  have : TractorHyp T_6_jet_trunc_residue := ⟨h_res⟩
  exact ⟨ft14_lightRebundle_readout,
         ft14_stepTractorAffine_of_schouten_zero,
         ft14_stepTractorAffine⟩

end

end ProjectiveTwistorEinsteinGerms.Cards
