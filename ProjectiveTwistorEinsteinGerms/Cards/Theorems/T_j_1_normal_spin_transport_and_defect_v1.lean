module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_1_normal_spin_and_lorentz_duality_v1

/-!
# Proposition J.1: Pre-Admission Normal Spin Transport, Conformal Splitting, and Exact Tractor Defect
(`T_j_1_normal_spin_transport_and_defect_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
**Appendix J.1 / Proposition J.1** (the v1.1 manuscript, L5020–5108)
BEFORE Einstein admission and with ZERO division by `Λ`:

1. **Conformal splitting transformation and normal tractor connection intertwining (L5064–5075)**:
   - Exact preservation of the tractor inner product `trFormAt` under both general nonzero scale
     rescalings `normalRescaledMetric g Ω` / `normalTractorScaleChange g Ω` and exponential
     rescalings `ĝ = e^{2ω} g` (`j1ConfMetric g ω` / `j1ConfSplitting g ω`), together with the
     covariant middle-slot law `μ̂_b = e^ω (μ_b + σ ∂_b ω)`.
   - Exact conformal Schouten transformation law
     `P̂_{bc} = P_{bc} - ∇_b ∇_c ω + ∂_b ω ∂_c ω - (1/2) |∇ω|² g_{bc}`.
   - Exact conformal intertwining of `normalTractorD` (`NormalTractorChangeLaws.conformal`) for
     general nonzero `Ω` and for exponential `e^ω` (zero Einstein assumption).
2. **Pre-admission rank-4 normal spin connection and exterior-square Pfaffian identity (L5075)**:
   - Einstein specialization `P^♯(v) = c θ_v` (valid for all `c ∈ ℂ`, including `c = 0`).
   - Skew-symmetry, Pfaffian identity `2 Pf(ℱ(σ, μ, ρ)) = 2 σ ρ + g(μ, μ) = trFormAt η`,
     determinant `det(ℱ) = Pf(ℱ)²`, and injectivity of `j1ExteriorSquareMap`.
   - Exact pre-admission exterior-square connection identity for arbitrary Schouten image
     `P_v_sharp`, tangent soldering `θ_v`, and trace-free spin-connection factors `(U, V)`:
     `ℱ(dσ, dμ, dρ) + (-Ωᵀ ℱ - ℱ Ω) = ℱ(dσ - g(θ_v, μ), dμ + U μ + μ Vᵀ + σ P_v_sharp + ρ θ_v, dρ - g(P_v_sharp, μ))`,
     with `trace(Ω) = 0` and exact identification `j1SpinMetricPair = metricPair FixedTangent.metric`.
3. **Exact pre-admission defect formula — Proposition J.1 (L5081–5107)**:
   - For ANY analytic symmetric nondegenerate metric `g` and ANY analytic scalar density `σ` at `x`:
     - Top slot: `(D_v I)_0 = 0`;
     - Middle slot: raised `(D_a I)^m = W^m_a = g^{mb} E_{ab}` (linear in `v`), lowered
       `g_{mb} (D_a I)^m = E_{ab} = j1TraceFreeHessSchouten g σ x a b`, symmetric and trace-free;
     - Bottom slot: `j1DefectCovDiv g σ x a = -3 (D_a I)_5`, i.e., `(D_a I)_5 = -(1/3) ∇^b E_{ab}`
       (linear in `v`);
     - Selected scale `σ = 1`: `D_a I = (0, P^∘_{ab}, -(1/4) ∂_a J)`;
     - Pointwise implication `D I = 0 → E = 0`, exact neighborhood equivalence
       `(∀ᶠ y, D I = 0) ↔ (∀ᶠ y, E = 0)`, and off-shell tractor norm / scale-change compatibility.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix

/-- Proposition J.1 (manuscript L5020–5108): conformal tractor splitting & intertwining,
pre-admission rank-4 normal spin connection exterior-square identity, and exact off-shell
normal-tractor defect formula `(0, E_{ab}, -(1/3) ∇^b E_{ab})`. -/
def T_j_1_normal_spin_transport_and_defect_v1 : Prop :=
  -- (1) Conformal splitting transformation, Schouten law, and normalTractorD intertwining (L5064–5075)
  ((∀ (g : MetricField) (Ω : Point → ℂ) (x : Point) (s₁ s₂ : Fin 6 → ℂ),
      (∀ i j, g x i j = g x j i) → Ω x ≠ 0 →
      trFormAt (normalRescaledMetric g Ω x)
        (normalTractorScaleChange g Ω x s₁) (normalTractorScaleChange g Ω x s₂) =
        trFormAt (g x) s₁ s₂) ∧
   (∀ (g : MetricField) (ω : Point → ℂ) (x : Point) (s s₁ s₂ : Fin 6 → ℂ),
      (g x).det ≠ 0 → (∀ i j, g x i j = g x j i) → DifferentiableAt ℂ ω x →
      j1ConfSplitting g ω x s 0 = Complex.exp (ω x) * s 0 ∧
      (∀ b : Index,
        j1LowerMu (j1ConfMetric g ω x) (j1ConfSplitting g ω x s) b =
          Complex.exp (ω x) * (j1LowerMu (g x) s b + s 0 * coordPartial b ω x)) ∧
      j1ConfSplitting g ω x s 5 =
        (Complex.exp (ω x))⁻¹ *
          (s 5 - metricPair (g x) (j1ConfUpsilon g ω x) (trMu s) -
            (s 0 / 2) * metricPair (g x) (j1ConfUpsilon g ω x) (j1ConfUpsilon g ω x)) ∧
      trFormAt (j1ConfMetric g ω x) (j1ConfSplitting g ω x s₁) (j1ConfSplitting g ω x s₂) =
        trFormAt (g x) s₁ s₂) ∧
   (∀ (g : MetricField) (ω : Point → ℂ) (x : Point),
      (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
      (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → AnalyticAt ℂ ω x →
      ∀ b c : Index,
        normalSchouten (j1ConfMetric g ω) x b c =
          normalSchouten g x b c - normalHessian g ω x b c +
            coordPartial b ω x * coordPartial c ω x -
            (1 / 2 : ℂ) * metricPair (g x) (j1ConfUpsilon g ω x) (j1ConfUpsilon g ω x) * g x b c) ∧
   (∀ (g : MetricField) (Ω : Point → ℂ) (s : Point → Fin 6 → ℂ) (x : Point),
      (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
      (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
      AnalyticAt ℂ Ω x → Ω x ≠ 0 → AnalyticAt ℂ s x →
      ∀ v : Point,
        normalTractorD (normalRescaledMetric g Ω) (fun y => normalTractorScaleChange g Ω y (s y)) x v =
          normalTractorScaleChange g Ω x (normalTractorD g s x v)) ∧
   (∀ (g : MetricField) (ω : Point → ℂ) (s : Point → Fin 6 → ℂ) (x : Point),
      (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
      (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
      AnalyticAt ℂ ω x → AnalyticAt ℂ s x →
      ∀ v : Point,
        normalTractorD (j1ConfMetric g ω) (fun y => j1ConfSplitting g ω y (s y)) x v =
          j1ConfSplitting g ω x (normalTractorD g s x v))) ∧
  -- (2) Pre-admission rank-4 normal spin connection and exterior-square Pfaffian identity (L5075)
  ((∀ (c : ℂ) (θ_v : Matrix (Fin 2) (Fin 2) ℂ),
      j1SpinConnBlock (c • θ_v) θ_v =
        j1Block4 0 (Complex.I • θ_v) ((c * Complex.I) • j1Adj2 θ_v) 0) ∧
   (∀ (u v : Point),
      j1SpinMetricPair (j1PointToMat u) (j1PointToMat v) = metricPair FixedTangent.metric u v) ∧
   (∀ (P : Matrix Index Index ℂ) (v μ : Point),
      (∀ i j, P i j = P j i) →
      j1SpinMetricPair (j1PointToMat ((FixedTangent.metric⁻¹ * P).mulVec v)) (j1PointToMat μ) =
        metricPair P v μ) ∧
   (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (j1ExteriorSquareMap σ μ ρ).transpose = -j1ExteriorSquareMap σ μ ρ ∧
      2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) = 2 * σ * ρ + j1SpinMetricPair μ μ ∧
      2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) =
        trFormAt FixedTangent.metric (trVec σ (j1MatToPoint μ) ρ) (trVec σ (j1MatToPoint μ) ρ) ∧
      (j1ExteriorSquareMap σ μ ρ).det = (j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ)) ^ 2) ∧
   (∀ (σ₁ σ₂ ρ₁ ρ₂ : ℂ) (μ₁ μ₂ : Matrix (Fin 2) (Fin 2) ℂ),
      j1ExteriorSquareMap σ₁ μ₁ ρ₁ = j1ExteriorSquareMap σ₂ μ₂ ρ₂ ↔
        σ₁ = σ₂ ∧ μ₁ = μ₂ ∧ ρ₁ = ρ₂) ∧
   (∀ (U V P_v_sharp θ_v μ dμ : Matrix (Fin 2) (Fin 2) ℂ) (σ ρ dσ dρ : ℂ),
      U.trace = 0 → V.trace = 0 →
      (j1FullSpinConn U V P_v_sharp θ_v).trace = 0 ∧
      j1ExteriorSquareMap dσ dμ dρ +
        j1ExteriorConnAction (j1FullSpinConn U V P_v_sharp θ_v) (j1ExteriorSquareMap σ μ ρ) =
      j1ExteriorSquareMap
        (dσ - j1SpinMetricPair θ_v μ)
        (dμ + U * μ + μ * V.transpose + σ • P_v_sharp + ρ • θ_v)
        (dρ - j1SpinMetricPair P_v_sharp μ))) ∧
  -- (3) Exact pre-admission defect formula — Proposition J.1 (L5081–5107, zero Einstein assumption)
  (∀ (g : MetricField) (σ : Point → ℂ) (x : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → AnalyticAt ℂ σ x →
    -- (3a) Top slot vanishes identically
    (∀ v : Point, j1NormalTractorDefect g σ x v 0 = 0) ∧
    -- (3b) Middle slot raised, lowered, symmetric, and trace-free
    (∀ a m : Index,
      trMu (j1NormalTractorDefect g σ x (Pi.single a 1)) m = j1RaisedDefect g σ x a m) ∧
    (∀ (v : Point) (m : Index),
      trMu (j1NormalTractorDefect g σ x v) m = ∑ a : Index, v a * j1RaisedDefect g σ x a m) ∧
    (∀ a b : Index,
      j1LowerMu (g x) (j1NormalTractorDefect g σ x (Pi.single a 1)) b =
        j1TraceFreeHessSchouten g σ x a b ∧
      j1TraceFreeHessSchouten g σ x a b = j1TraceFreeHessSchouten g σ x b a) ∧
    ((∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * j1TraceFreeHessSchouten g σ x a b) = 0) ∧
    -- (3c) Bottom slot exact covariant divergence identity
    (∀ a : Index,
      j1DefectCovDiv g σ x a = -3 * j1NormalTractorDefect g σ x (Pi.single a 1) 5 ∧
      j1NormalTractorDefect g σ x (Pi.single a 1) 5 = -(1 / 3 : ℂ) * j1DefectCovDiv g σ x a) ∧
    (∀ v : Point,
      j1NormalTractorDefect g σ x v 5 = -(1 / 3 : ℂ) * ∑ a : Index, v a * j1DefectCovDiv g σ x a) ∧
    -- (3d) Selected scale σ = 1 specialization
    (∀ a b : Index,
      j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1) 0 = 0 ∧
      j1LowerMu (g x) (j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1)) b =
        generationTraceFreeSchouten g x a b ∧
      j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1) 5 =
        -(1 / 4 : ℂ) * coordPartial a (normalSchoutenTrace g) x) ∧
    -- (3e) Pointwise & neighborhood equivalence D I = 0 ↔ E = 0, plus off-shell norm & scale change
    ((∀ v : Point, j1NormalTractorDefect g σ x v = 0) →
      ∀ a b : Index, j1TraceFreeHessSchouten g σ x a b = 0) ∧
    ((∀ᶠ y in 𝓝 x, ∀ v : Point, j1NormalTractorDefect g σ y v = 0) ↔
      (∀ᶠ y in 𝓝 x, ∀ a b : Index, j1TraceFreeHessSchouten g σ y a b = 0)) ∧
    trFormAt (g x) (normalProlongationI g σ x) (normalProlongationI g σ x) =
      -(normalProlongationLambda g σ x) / 3 ∧
    (σ x ≠ 0 →
      normalTractorScaleChange g (fun y => (σ y)⁻¹) x (normalProlongationI g σ x) =
        trI (normalProlongationLambda g σ x) ∧
      ∀ b c : Index,
        generationTraceFreeSchouten (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
          (σ x)⁻¹ * j1TraceFreeHessSchouten g σ x b c))

end ProjectiveTwistorEinsteinGerms.Cards

end
