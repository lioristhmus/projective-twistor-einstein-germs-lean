module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Card 2B (Priority 2): Finite Six-Component Normal Tractor Prolongation and `normalized'` Bundle Completion (`T_6_3_finite_six_component_section_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports).

Proves two complementary Stage 1 theorems (strictly without any Cartan witness `W`):

1. **Concrete `W`-free §5.9 theorem (`HasCanonicalReadoutTranscriptOn P a U E₀`)**:
   Unconditionally constructs `(E, F)` (matching `T_6_3_wfree_finite_norm_from_readout_v1`)
   satisfying `HasFamilyUniformSec5TranscriptOn P a F.nearby E`,
   `HasSec5TranscriptSupplementCore P a E`, `IsFullFiniteSourceNormalizationV2 P a E F`, AND the
   full Priority 2 `HasFiniteSixComponentSectionProlongation P a E F` — including:
   - `normalized'` rank-6 tractor bundle completion on slots 7–11 (Gram determinant `-1`,
     `bundleToPhysical` transfer of `I` mod `ε^(N+1)`),
   - common marked ball `Metric.ball (0 : MPt) rSec` with `σ ε 0 = 1`, `F.X (.density false)`,
     six-component equality `selectedAuxiliaryTractor ≡ normalProlongationI (mod ε^(N+1))`,
     explicit 4-component gradient `trMu I_σ = normalGradient g_aux σ` connected to the 1-component
     ray Cauchy slope `Y(.cauchy i 1)`, norm `-εΛ/3`, numerical scalar `λ_σ ≡ εΛ`, trace-free
     Hessian–Schouten vanishing, `normalTractorD ≡ 0`, inverse scale change `≡ trI(εΛ)`,
     position pairing `= F.X (.density false)`, Einstein equation + all free records on `L.metric`
     mod `ε^(N+1)`, and 2nd-order spatial density / metric Taylor jets,
   - `C_Ω` ray Cauchy pushforward along the explicit rehit `frameChange` on every chart point
     `z ∈ (E.stage N p).chart i`.

2. **Universal abstract theorem for any `IsFullFiniteSourceNormalizationV2 P a E F` (zero `W`)**:
   Under the pure `F.X`-level flat-evaluation condition
   `∀ N p, p ∈ F.nearby → ∀ᶠ x in 𝓝 (0 : MPt), ∀ s, residue N (F.X N p (.evaluation true s) x) = x s`,
   proves `HasFiniteSixComponentSectionProlongationCore P a E F` on the exact same
   `(F.X, F.domain, F.formalMetric)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Card 2B (`T_6_3_finite_six_component_section_v1`): Priority 2 finite six-component normal
tractor prolongation, `normalized'` rank-6 tractor bundle completion, and `C_Ω` ray Cauchy
pushforward — both unconditionally in the `W`-free §5.9 construction and universally for any
`IsFullFiniteSourceNormalizationV2` satisfying the flat-evaluation condition on `F.X`. -/
def T_6_3_finite_six_component_section_v1 : Prop :=
  -- (1) Concrete `W`-free §5.9 construction: unconditional full `HasFiniteSixComponentSectionProlongation`
  (∀ (P : GenerationPresentation), IsP59RepairPresentation P →
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
    ∀ (E₀ : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
      HasCanonicalReadoutTranscriptOn P a U E₀ →
      ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
        HasFamilyUniformSec5TranscriptOn P a F.nearby E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        IsFullFiniteSourceNormalizationV2 P a E F ∧
        HasFiniteSixComponentSectionProlongation P a E F ∧
        ∃ (δ R : ℕ → ℝ),
          (∀ N, 0 < δ N ∧ 1 < R N ∧ δ (N + 1) ≤ δ N ∧ R (N + 1) ≤ R N) ∧
          E = p59ShrinkTranscriptTubes E₀ δ R ∧
          F.nearby ⊆ U) ∧
  -- (2) Universal abstract theorem for any `IsFullFiniteSourceNormalizationV2` (zero `W`)
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
    IsGenerationPresentation P →
    IsFullFiniteSourceNormalizationV2 P a E F →
    (∀ N p, p ∈ F.nearby →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ s : Index,
        residue N (F.X N p (.evaluation true s) x) = x s) →
    HasFiniteSixComponentSectionProlongationCore P a E F)

end ProjectiveTwistorEinsteinGerms.Cards

end
