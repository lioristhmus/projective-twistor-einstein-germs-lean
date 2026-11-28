module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_option_b2_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Theorem 6.3 Option B-2 Helper: `W`-Free Full Finite Normalization From Canonical Readout Transcript

Pure statement card (zero `T_*` / `C_*` imports).
Given a fixed `IsP59RepairPresentation P`, any bounded holomorphic family (or single input)
`IsGenerationInput a`, and a canonical-readout family-uniform §5 execution transcript `(E₀, U)`
(`HasCanonicalReadoutTranscriptOn P a U E₀`), constructs strictly without any Cartan witness `W`
or nonlinear Einstein solver:
* a tube-shrunk V2 strict §5 execution transcript `E = p59ShrinkTranscriptTubes E₀ δ R` (for a
  monotone nonincreasing tube sequence `0 < δ N`, `1 < R N`) satisfying the hoisted
  precompact-domain predicate `HasFamilyUniformSec5TranscriptOn P a F.nearby E` (resolving Audit
  Finding #4 with one `N`-independent precompact open `F.nearby ⊆ U` and one unified `η > 0`
  across all 16 entries of `rawMetric` and `density`) and `HasSec5TranscriptSupplementCore P a E`,
  and
* a full Option B-2 finite normalizer `F` satisfying `IsFullFiniteSourceNormalizationV2 P a E F`
  (N1 off-shell normalizer + mod-`ε^(N+1)` `IsFiniteStoredCauchySection N` + N2 all 7 restored
  fields of `IsFinitePhysicalRayTransport` + direct raw-stage `IsFiniteRehitOpticalComparison` +
  all 10 v10 launch clauses).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- `W`-free Stage-1 helper constructing `(E, F)` satisfying `HasFamilyUniformSec5TranscriptOn P a
F.nearby E`, `HasSec5TranscriptSupplementCore P a E`, and `IsFullFiniteSourceNormalizationV2 P a E F`
directly from a canonical-readout family-uniform §5 transcript `(E₀, U)`, exposing the monotone
tube-shrinking relation `E = p59ShrinkTranscriptTubes E₀ δ R` and `F.nearby ⊆ U`. -/
def T_6_3_wfree_finite_norm_from_readout_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsP59RepairPresentation P →
  ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
  ∀ (E₀ : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
    HasCanonicalReadoutTranscriptOn P a U E₀ →
    ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
      HasFamilyUniformSec5TranscriptOn P a F.nearby E ∧
      HasSec5TranscriptSupplementCore P a E ∧
      IsFullFiniteSourceNormalizationV2 P a E F ∧
      ∃ (δ R : ℕ → ℝ),
        (∀ N, 0 < δ N ∧ 1 < R N ∧ δ (N + 1) ≤ δ N ∧ R (N + 1) ≤ R N) ∧
        E = p59ShrinkTranscriptTubes E₀ δ R ∧
        F.nearby ⊆ U

end ProjectiveTwistorEinsteinGerms.Cards

end
