module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_gen_defs_v1

/-!
# Statement Card: Generalized-Radius Single-Decomposition Global Density & Auxiliary Metric (Track 6.2-U)

Generalized-radius (`1 < Tc < Tb`) counterpart of `T_6_2_an49_aux_single`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1249–1255).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology BigOperators

/-- Generalized-radius single-decomposition global density and auxiliary metric from core data. -/
def T_6_2_an49_aux_single_gen_v1 : Prop :=
  ∀ {Tc Tb : ℝ}, 1 < Tc → Tc < Tb →
  ∀ {k : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {a : GenerationInput k} {W : CartanGenerationWitness k},
      IsCartanGenerationWitness P a W → W.Tb = Tb →
    ∀ {I : (GenerationParam k × ℂ) × MPt → MPt} {ρE : ℝ}
      {N : Set (GenerationParam k)} {δ Rd r rg aff δ₁ R₁ η m : ℝ}
      {Yd : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k → ℂ → StoredRayTuple ℂ},
      (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y ∈ Metric.ball (0 : MPt) ρE,
        AnalyticAt ℂ I ((p, ε), y)) →
      (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
        storedEval (Yd dens p ε) true x = I ((p, ε), x)) →
      1 < Rd →
      (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
        Yd dens p ε (.density false) x = dens ((p, ε), x)) →
      (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
        m' ≤ rg → ∀ s, AN49SuppliedComponent s →
        StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens) s) →
      (∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
        ∀ dens : (GenerationParam k × ℂ) × MPt → ℂ, (∀ q x, dens (q, x) ≠ 0) →
          (∀ q, dens (q, 0) = 1) →
        ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
          (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
          (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
          (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
          (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart),
          AN49OuterClause a W (an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
            (Yd dens) opt bound Gt Ht It Xt Tt comparison) ∧
          AN49NormalizerInputs P W (an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
            (Yd dens) opt bound Gt Ht It Xt Tt comparison) ∧
          AN49LaunchCore P a W (an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
            (Yd dens) opt bound Gt Ht It Xt Tt comparison)) →
      r ≤ ρE →
      ∀ {S : Set ((GenerationParam k × ℂ) × MPt)}, IsOpen S →
      (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
        ∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ S) →
      AnalyticOnNhd ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
        ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
            (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) S →
      (∀ w ∈ S, ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
          FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
            (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) →
      (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
          (W.metric w.1.1 w.1.2) w.2).det ≠ 0) →
      (∀ w ∈ S, w.2 = 0 → (∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
          FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
            (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) = 4) →
      (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
        ∀ x ∈ Metric.ball (0 : MPt) ρE, ‖I ((p, ε), x)‖ < W.chartRadius / 5) →
      ∃ dens : (GenerationParam k × ℂ) × MPt → ℂ,
        AnalyticOnNhd ℂ dens S ∧ (∀ q x, dens (q, x) ≠ 0) ∧ (∀ q, dens (q, 0) = 1) ∧
        (∀ w ∈ S, 4 * dens w ^ 2 =
          ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
            ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
              (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) ∧
        ∀ r' m' : ℝ, 0 < r' → 0 < m' → r' + m' ≤ r → m' ≤ m → m' ≤ rg →
        ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
          (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
          (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
          (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
          (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart)
          (B : AnalyticGenerationNormalization k),
          B = an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens) opt bound
            Gt Ht It Xt Tt comparison →
          ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
            IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε)

end ProjectiveTwistorEinsteinGerms.Cards

end
