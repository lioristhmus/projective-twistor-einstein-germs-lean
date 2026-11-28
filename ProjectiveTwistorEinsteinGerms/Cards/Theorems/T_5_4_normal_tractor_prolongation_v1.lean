module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_normal_prolongation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

/-!
# Normal Standard-Tractor Prolongation and Conformal Einstein Identity (Section 5, Prop 5.4, v1)

Standard lemma statement card bundling the six Proposition 5.4 (eqs. (30')–(30''), manuscript
L974–996) prolongation and conformal Einstein identities:
1. `normalProlongation_parallel_and_const_lambda`: `(∇²σ + Pσ)_0 = 0` near `x` implies
   `normalTractorD g (normalProlongationI g σ) x = 0` and `d λ_σ(x) = 0`;
2. `normalProlongation_norm`: `trFormAt (g x) (I_σ x) (I_σ x) = -λ_σ(x) / 3`;
3. `normalProlongation_scaleChange_eq_trI`: `normalTractorScaleChange g σ⁻¹ x (I_σ x) = trI (λ_σ x)`;
4. `conformal_traceFreeSchouten_eq`: `generationTraceFreeSchouten (σ⁻² g) = σ⁻¹ (∇²σ + Pσ)_0`;
5. `conformal_einstein_of_prolongation`: `(∇²σ + Pσ)_0 = 0` with `σ x ≠ 0` implies
   `P^{σ⁻² g} = (λ_σ / 6) (σ⁻² g)` and `Ric(σ⁻² g) = λ_σ (σ⁻² g)` without dividing by `λ_σ`;
6. `normalProlongation_jet_of_traceFree`: modulo-`ε^(N+1)` jet version for analytic families
   `(g ε, σ ε)` on `ball (0 : MPt) r`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter
open scoped Topology

def T_5_4_normal_tractor_prolongation_v1 : Prop :=
  -- (1) normalProlongation_parallel_and_const_lambda
  (∀ (g : MetricField) (σ : Point → ℂ) (x : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → AnalyticAt ℂ σ x →
    (∀ᶠ y in 𝓝 x, ∀ a b : Index, normalTraceFreeHessianSchouten g σ y a b = 0) →
    (∀ v : Point, normalTractorD g (normalProlongationI g σ) x v = 0) ∧
    (∀ v : Point, fderiv ℂ (normalProlongationLambda g σ) x v = 0)) ∧
  -- (2) normalProlongation_norm
  (∀ (g : MetricField) (σ : Point → ℂ) (x : Point),
    trFormAt (g x) (normalProlongationI g σ x) (normalProlongationI g σ x) =
      -(normalProlongationLambda g σ x) / 3) ∧
  -- (3) normalProlongation_scaleChange_eq_trI
  (∀ (g : MetricField) (σ : Point → ℂ) (x : Point),
    DifferentiableAt ℂ σ x → σ x ≠ 0 →
    normalTractorScaleChange g (fun y => (σ y)⁻¹) x (normalProlongationI g σ x) =
      trI (normalProlongationLambda g σ x)) ∧
  -- (4) conformal_traceFreeSchouten_eq
  (∀ (g : MetricField) (σ : Point → ℂ) (x : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
    AnalyticAt ℂ σ x → σ x ≠ 0 → ∀ (b c : Index),
    generationTraceFreeSchouten (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      (σ x)⁻¹ * normalTraceFreeHessianSchouten g σ x b c) ∧
  -- (5) conformal_einstein_of_prolongation
  (∀ (g : MetricField) (σ : Point → ℂ) (x : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
    AnalyticAt ℂ σ x → σ x ≠ 0 →
    (∀ a b : Index, normalTraceFreeHessianSchouten g σ x a b = 0) → ∀ (b c : Index),
    normalSchouten (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      (normalProlongationLambda g σ x / 6) * normalRescaledMetric g (fun y => (σ y)⁻¹) x b c ∧
    generationRicci (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      normalProlongationLambda g σ x * normalRescaledMetric g (fun y => (σ y)⁻¹) x b c) ∧
  -- (6) normalProlongation_jet_of_traceFree
  (∀ {N : ℕ} {r : ℝ}, 0 < r →
    ∀ (g : ℂ → MetricField) (σ : ℂ → Point → ℂ),
    (∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x)) →
    (∀ x ∈ ball (0 : MPt) r, g 0 x = FixedTangent.metric) →
    (∀ x ∈ ball (0 : MPt) r, ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), ∀ a b : Index,
      g p.1 p.2 a b = g p.1 p.2 b a) →
    (∀ x ∈ ball (0 : MPt) r, AnalyticAt ℂ (fun p : ℂ × MPt => σ p.1 p.2) (0, x)) →
    (∀ x ∈ ball (0 : MPt) r, σ 0 x ≠ 0) →
    (∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => normalTraceFreeHessianSchouten (g ε) (σ ε) x a b) = 0) →
    let g_phys : ℂ → MetricField := fun ε => normalRescaledMetric (g ε) (fun y => (σ ε y)⁻¹)
    (∀ x ∈ ball (0 : MPt) r, ∀ v : Point, ∀ q : Fin 6,
      jetTrunc N (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v q) = 0) ∧
    (∀ x ∈ ball (0 : MPt) r,
      jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) x) =
        jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) 0)) ∧
    (∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => generationRicci (g_phys ε) x a b) =
        jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) 0 * g_phys ε x a b)) ∧
    (∀ x ∈ ball (0 : MPt) r, ∀ q : Fin 6,
      jetTrunc N (fun ε => normalTractorScaleChange (g ε) (fun y => (σ ε y)⁻¹) x
          (normalProlongationI (g ε) (σ ε) x) q) =
        jetTrunc N (fun ε => trI (normalProlongationLambda (g ε) (σ ε) 0) q)))

end ProjectiveTwistorEinsteinGerms.Cards

end
