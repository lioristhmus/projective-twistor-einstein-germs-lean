module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Marked Gram Normalization and `O(1, 1)` Global Section Coboundary (FT13)

Statement card bundling the 6 theorems from `FT13MarkedGramAndCoboundary` (v044),
ported natively onto registered `trialMetricOfGraph` from `D_5_moser_sky_defs_v1`
(transitively imported via `D_5_ft14_step_defs_v1`):
1. `ft13_jetTrunc_comp_highest_shift`
2. `ft13_o1_linear`
3. `ft13_o11_bilinear_of_two_edges`
4. `ft13_o11_zero_of_four_eval`
5. `ft13_o11_global_section`
6. `ft13_marked_gram_of_cubic_gauge`
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

def T_5_ft13_marked_gram_coboundary_v1 : Prop :=
  -- (1) ft13_jetTrunc_comp_highest_shift
  (∀ {ι : Type} [Fintype ι] (N : ℕ) {f : (ι → ℂ) → ℂ} {y : ℂ → ι → ℂ} (δ : ι → ℂ),
    AnalyticAt ℂ f (y 0) → AnalyticAt ℂ y 0 →
    jetTrunc (N + 1) (fun ε => f (y ε + ε ^ (N + 1) • δ) - f (y ε)) =
      (fderiv ℂ f (y 0) δ) • highestGenerator N) ∧
  -- (2) ft13_o1_linear
  (∀ {r : ℝ}, 1 < r → ∀ {f g : ℂ → ℂ},
    DifferentiableOn ℂ f (ball (0 : ℂ) r) →
    DifferentiableOn ℂ g (ball (0 : ℂ) r) →
    (∀ z : ℂ, r⁻¹ < ‖z‖ → ‖z‖ < r → z⁻¹ * f z = g z⁻¹) →
    ∀ z ∈ ball (0 : ℂ) r, f z = f 0 + deriv f 0 * z) ∧
  -- (3) ft13_o11_bilinear_of_two_edges
  (∀ {r : ℝ}, 1 < r → ∀ {f00 f10 f01 : K5Dir → ℂ},
    AnalyticOnNhd ℂ f00 (ball (0 : K5Dir) r) →
    AnalyticOnNhd ℂ f10 (ball (0 : K5Dir) r) →
    AnalyticOnNhd ℂ f01 (ball (0 : K5Dir) r) →
    (∀ ϱ ζ : ℂ, ‖ϱ‖ < r → r⁻¹ < ‖ζ‖ → ‖ζ‖ < r → ζ * f10 ![ϱ, ζ⁻¹] = f00 ![ϱ, ζ]) →
    (∀ ϱ ζ : ℂ, r⁻¹ < ‖ϱ‖ → ‖ϱ‖ < r → ‖ζ‖ < r → ϱ * f01 ![ϱ⁻¹, ζ] = f00 ![ϱ, ζ]) →
    ∀ q ∈ ball (0 : K5Dir) r,
      f00 q = ft2FlatScalar (false, false) (generationEvaluation f00) q) ∧
  -- (4) ft13_o11_zero_of_four_eval
  (∀ {r : ℝ}, 1 < r → ∀ {f00 f10 f01 : K5Dir → ℂ},
    AnalyticOnNhd ℂ f00 (ball (0 : K5Dir) r) →
    AnalyticOnNhd ℂ f10 (ball (0 : K5Dir) r) →
    AnalyticOnNhd ℂ f01 (ball (0 : K5Dir) r) →
    (∀ ϱ ζ : ℂ, ‖ϱ‖ < r → r⁻¹ < ‖ζ‖ → ‖ζ‖ < r → ζ * f10 ![ϱ, ζ⁻¹] = f00 ![ϱ, ζ]) →
    (∀ ϱ ζ : ℂ, r⁻¹ < ‖ϱ‖ → ‖ϱ‖ < r → ‖ζ‖ < r → ϱ * f01 ![ϱ⁻¹, ζ] = f00 ![ϱ, ζ]) →
    (∀ a b : Bool, f00 ![if a then 1 else 0, if b then 1 else 0] = 0) →
    (∀ q ∈ ball (0 : K5Dir) r, f00 q = 0) ∧
    (∀ q ∈ ball (0 : K5Dir) r, f10 q = 0) ∧
    (∀ q ∈ ball (0 : K5Dir) r, f01 q = 0)) ∧
  -- (5) ft13_o11_global_section
  (∀ {r : ℝ}, 1 < r → ∀ (ψ : K5Chart → K5Dir → ℂ),
    (∀ i, AnalyticOnNhd ℂ (ψ i) (ball (0 : K5Dir) r)) →
    (∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap r σ τ,
      k5Multiplier σ.swap τ.swap ![0, 0, p.1, 0, p.2] * ψ σ.swap ![p.1, p.2] =
        ψ τ.swap ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2]) →
    ∀ i, ∀ q ∈ ball (0 : K5Dir) r,
      ψ i q = ft2FlatScalar i (generationEvaluation (ψ (false, false))) q) ∧
  -- (6) ft13_marked_gram_of_cubic_gauge
  (∀ {N : ℕ} {P : GenerationPresentation} (S : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ},
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P S r_pt r_dir ρ₀ →
    (∀ i j m, S.logCoeff i j m ∈ k5CubicGauge (S.overlap j i)) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ a₁ b₁ : Bool,
      S.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
    (∀ k, 1 ≤ k → k ≤ N + 1 →
      ∀ i : K5Chart, (i = (false, false) ∨ i = (true, false) ∨ i = (false, true)) →
      ∀ q ∈ ball (0 : K5Dir) r_dir,
        jetCoeff (N + 1) (S.graph i 0 q) k = 0 ∧
        fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x q) k) 0 = 0) ∧
    (∀ a b : Index,
      jetTrunc (N + 1) (fun ε =>
        trialMetricOfGraph (fun e => ft4GraphLift S.graph e (false, false)) ε 0 a b) =
        metricOver (JetAlgebra (N + 1)) a b))

end ProjectiveTwistorEinsteinGerms.Cards
