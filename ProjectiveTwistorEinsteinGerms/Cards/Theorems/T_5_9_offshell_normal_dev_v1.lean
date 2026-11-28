module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B1: Off-Shell Exact-Marked Geodesic-Normal Development (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Develops the family-uniform stage-`N` raw metric `(E.readout N p).lift.rawMetric` into a jointly
`(p, ε, x)`-analytic, exact-marked (`g_off p ε 0 = η`), exact-symmetric, exact radial-geodesic-normal
off-shell metric `g_off` over an open precompact neighborhood `U₁ ⊇ closure U₀`, together with the
analytic coordinate diffeomorphisms `fromNormal`, `toNormal`, geodesic flow `rawGeodesic`, and the
certified formal normal metric `formalMetric` (`IsFiniteGenerationMetric N`), without Cartan witness
`W` or nonlinear Einstein solvers.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

def T_5_9_offshell_normal_dev_v1 : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {U U₀ : Set (GenerationParam k)}
    {δ R rPt rDir η : ℝ},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    HasSec5ExecutionTranscript P a E →
    HasMarkedReadoutMetrics a E →
    IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
    IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p)) →
    ∃ (U₁ : Set (GenerationParam k)) (η₁ r₁ ρg Kg Tg : ℝ)
      (g_off : GenerationParam k → ℂ → MetricField)
      (fromNormal toNormal : GenerationParam k → ℂ → MPt → MPt)
      (rawGeodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point)
      (formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)),
      IsOpen U₁ ∧ closure U₀ ⊆ U₁ ∧ closure U₁ ⊆ U ∧ IsCompact (closure U₁) ∧
      r₁ ≤ rPt ∧
      IsOffshellNormalDev a U₁ η₁ r₁ ρg Kg Tg
        (fun p => (E.readout N p).lift.rawMetric) g_off fromNormal toNormal
        rawGeodesic formalMetric

end ProjectiveTwistorEinsteinGerms.Cards

end
