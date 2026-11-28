module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B1a: Stage-`N` Flatness at `ε = 0` and Symmetric Pre-Conjugation `Q(p, ε)` (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Given a family-uniform stage-`N` raw metric `g_raw(p, ε)` from `IsFamilyUniformStageData` and
`HasMarkedReadoutMetrics`, establishes:
1. global symmetry of `g_raw p` on `ball 0 η ×ˢ ball 0 rPt`,
2. exact flatness `g_raw p 0 x = FixedTangent.metric` on `ball 0 rPt`,
3. a precompact open intermediate neighborhood `U₁` (`closure U₀ ⊆ U₁`, `closure U₁ ⊆ U`),
4. a jointly analytic invertible matrix family `Q(p, ε)` on `U₁ ×ˢ ball 0 η_q` with
   `Q(p, 0) = 1`, `Q(p, ε) ≡ 1 mod ε^(N+1)`, `Q(p, ε)⁻¹ ≡ 1 mod ε^(N+1)`,
   `Q(p, ε)ᵀ * g_raw(p, ε, 0) * Q(p, ε) = FixedTangent.metric` exactly, and uniform operator bounds
   so that `g_lin(p, ε) := pullback (Q p ε).mulVec (g_raw p ε)` is jointly analytic, symmetric,
   nondegenerate, exact-marked (`g_lin p ε 0 = η`), flat at `ε = 0`, and uniformly bounded with
   its inverse on `(U₁ ×ˢ ball 0 η_q) ×ˢ ball 0 r_lin`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

def T_5_9_offshell_metric_sqrt_v1 : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {U U₀ : Set (GenerationParam k)}
    {δ R rPt rDir η : ℝ},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    HasSec5ExecutionTranscript P a E →
    HasMarkedReadoutMetrics a E →
    IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
    IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p)) →
    let g_raw : GenerationParam k → ℂ → MetricField := fun p => (E.readout N p).lift.rawMetric
    ∃ (U₁ : Set (GenerationParam k)) (η_q r_lin B_lin : ℝ)
      (Q : GenerationParam k → ℂ → Matrix Index Index ℂ),
      IsOpen U₁ ∧ closure U₀ ⊆ U₁ ∧ closure U₁ ⊆ U ∧ IsCompact (closure U₁) ∧
      0 < η_q ∧ η_q ≤ η ∧ 0 < r_lin ∧ 2 * r_lin ≤ rPt ∧ 0 < B_lin ∧
      (∀ p ∈ U, ∀ ε ∈ ball (0 : ℂ) η, ∀ x ∈ ball (0 : MPt) rPt,
        ∀ i j : Index, g_raw p ε x i j = g_raw p ε x j i) ∧
      (∀ p ∈ U, ∀ x ∈ ball (0 : MPt) rPt, g_raw p 0 x = FixedTangent.metric) ∧
      (∀ i j : Index, AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ => Q v.1 v.2 i j)
        (U₁ ×ˢ ball (0 : ℂ) η_q)) ∧
      (∀ i j : Index, AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ => (Q v.1 v.2)⁻¹ i j)
        (U₁ ×ˢ ball (0 : ℂ) η_q)) ∧
      (∀ p ∈ U₁, Q p 0 = 1) ∧
      (∀ p ∈ U₁, ∀ i j : Index,
        jetTrunc N (fun ε => Q p ε i j) = algebraMap ℂ _ ((1 : Matrix Index Index ℂ) i j) ∧
        jetTrunc N (fun ε => (Q p ε)⁻¹ i j) = algebraMap ℂ _ ((1 : Matrix Index Index ℂ) i j)) ∧
      (∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η_q,
        (Q p ε).det ≠ 0 ∧
        (Q p ε).transpose * g_raw p ε 0 * Q p ε = FixedTangent.metric ∧
        (∀ x : Point, ‖(Q p ε).mulVec x‖ ≤ 2 * ‖x‖ ∧ ‖(Q p ε)⁻¹.mulVec x‖ ≤ 2 * ‖x‖)) ∧
      let g_lin : GenerationParam k → ℂ → MetricField :=
        fun p ε => ActualNonlinearMetricPullback.pullback (Q p ε).mulVec (g_raw p ε)
      (∀ i j : Index, AnalyticOnNhd ℂ
        (fun v : (GenerationParam k × ℂ) × Point => g_lin v.1.1 v.1.2 v.2 i j)
        ((U₁ ×ˢ ball (0 : ℂ) η_q) ×ˢ ball (0 : Point) r_lin)) ∧
      (∀ p ∈ U₁, ∀ x ∈ ball (0 : Point) r_lin, g_lin p 0 x = FixedTangent.metric) ∧
      (∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η_q,
        g_lin p ε 0 = FixedTangent.metric ∧
        ∀ x ∈ ball (0 : Point) r_lin,
          (∀ i j : Index, g_lin p ε x i j = g_lin p ε x j i) ∧
          (g_lin p ε x).det ≠ 0 ∧
          ∀ i j : Index, ‖g_lin p ε x i j‖ ≤ B_lin ∧ ‖(g_lin p ε x)⁻¹ i j‖ ≤ B_lin)

end ProjectiveTwistorEinsteinGerms.Cards

end
