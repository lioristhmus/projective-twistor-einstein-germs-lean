module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_option_b2_interfaces_v1

/-!
# Theorem 6.3 Option B-2 Final Milestone: Coefficient Comparison and Common Convergence (`T_6_3_coefficient_comparison_convergence_v2`)

Final Option B-2 milestone statement `T_6_3_coefficient_comparison_convergence_v2` for Theorem 6.3
of `source/paper-v1.0/manuscript.md` (§6.3, L1279–1309), upgrading the Option B-1 milestone
`T_6_3_coefficient_comparison_convergence_v1` by closing N1, N2, N3, and N4 while keeping N5
(`a.spin`/`a.spinInv` → §8.3 / `2.4-D`) and N6 (cross-input compatibility → §8.1 / Thm 2.4)
explicitly separated:

1. **Single fixed admissible presentation `P`** (`Q7` / `6.3-E`): one `P` satisfies
   `IsP59RepairPresentation P` (strictly implying `IsGenerationPresentation P ∧
   IsFixedSec5CochainOperations P`, with uniform Appendix C.1 linear S-1 repair) across all
   bounded families, single original inputs, and universal comparisons.
2. **Branch 1 (Bounded holomorphic families, `Q1` / `6.3-A`) & Branch 2 (Single original input
   corollary, including `Λ = 0`)**:
   - **Finite side (N1 + N2, strictly `W`-free and independent of `(Tc, Tb, Tin, W)`)**: there exist
     `(E, F)` satisfying:
     * `HasFamilyUniformSec5TranscriptOn P a F.nearby E` (hoisting the single `N`-independent
       precompact open `F.nearby` outside `∀ N` with one unified `η > 0` across all 16 entries of
       `rawMetric` and `density`, plus `HasFamilyUniformSec5TranscriptV2 P a E` closing M1/M2/M4),
     * `HasSec5TranscriptSupplementCore P a E`, and
     * `IsFullFiniteSourceNormalizationV2 P a E F` (N1 `W`-free off-shell normalizer + off-shell
       faithful mod-`ε^(N+1)` `IsFiniteStoredCauchySection N` [L1283] + N2 all 7 restored fields
       of `IsFinitePhysicalRayTransport` + direct raw-stage `IsFiniteRehitOpticalComparison` +
       all 10 v10 launch clauses).
   - **Analytic side (N3 + N4, wired to closed Proposition 6.1 Plan B and Proposition 6.2 Plan B)**:
     for all arbitrary amplitude radii `1 < Tc < Tb < Tin`:
     * **(A)** Proposition 6.1 Plan B existence: `∃ W, IsProp61AnalyticWitness P a Tb Tin W`, and
     * **(B)** N4 universal `∀ W` + N3 uniform optics + full Theorem 6.3 comparison/convergence:
       for every `W` with `IsProp61AnalyticWitness P a Tb Tin W`, there exist
       `(B, ℓ, ℓMax, K, Cc)` with `B.Tc = Tc`,
       `IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc` (N3 uniform ray margin `ℓ`, outer
       bound `ℓMax`, potential bound `K`, operator norm bounds `exp(ℓMax * (1 + K))` and
       `Cc * exp(ℓMax * (1 + K))`, `HasCanonicalSectionPreservation`, and
       `HasStoredTwoSidedInversesAndCocycles`),
       `FNCUniformFreshOpticsShrinkable P W B ℓMax K`, and
       `StoredTupleAgreementStrictV2 a F B` (`X_N = j_ε^N Y_C`, projective truncation
       compatibility, `ε = 1` series convergence, Q9 conditional and uniform Cauchy tail estimates
       eq. (42), two-sided inverses/cocycles, and L1307 spatial + joint `(p, x)` transverse-jet
       Cauchy bounds).
3. **Branch 3a (Universal comparison, `Q5`)**: any `(E, W, F, B)` sharing `P` under the general v10
   predicates (`HasSec5ExecutionTranscript`, `IsCartanGenerationWitness`,
   `IsLaunchFiniteSourceNormalization`, `IsLaunchAnalyticNormalization`) satisfy
   `StoredTupleAgreementStrictV2 a F B`.
4. **Branch 3b (Finite-side `N`-jet uniqueness, `Q4` / `6.3-B` core)**: any two finite
   normalizations `(E₁, F₁)` and `(E₂, F₂)` for the same `(P, a)` agree as spatial germs at
   `StoredSkyCore s` at every truncation order `N`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Theorem 6.3 Option B-2 final milestone (`T_6_3_coefficient_comparison_convergence_v2`):
closes N1 (`W`-free off-shell finite normalization + mod-`ε^(N+1)` Cauchy section), N2 (all 7
restored fields of `IsFinitePhysicalRayTransport` + `IsFiniteRehitOpticalComparison`), N3 (uniform
ray disc length `ℓ`, `ℓMax`, `K`, `exp(ℓMax * (1 + K))`), N4 (universal `∀ W` over arbitrary
`1 < Tc < Tb < Tin` wired to closed Prop 6.1-B and Prop 6.2-B), and Audit Finding #4 (single
`N`-independent precompact open `F.nearby` with unified `η > 0`). -/
def T_6_3_coefficient_comparison_convergence_v2 : Prop :=
  let OptionB2FamilyConclusion :=
    fun (k : ℕ) (P : GenerationPresentation) (a : GenerationInput k) =>
      ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
        HasFamilyUniformSec5TranscriptOn P a F.nearby E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        IsFullFiniteSourceNormalizationV2 P a E F ∧
        ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
          (∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W) ∧
          ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
            ∃ (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
              B.Tc = Tc ∧
              IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc ∧
              FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧
              StoredTupleAgreementStrictV2 a F B
  ∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    -- Branch 1: bounded holomorphic family (Q1 / 6.3-A; Option B-2 N1 + N2 + N3 + N4)
    (∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      OptionB2FamilyConclusion k P a) ∧
    -- Branch 2: single original input corollary (Q1 / constant family, including Λ = 0)
    (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
      OptionB2FamilyConclusion 0 P (singleGenerationInput Λ a)) ∧
    -- Branch 3a: universal comparison for arbitrary normalizations sharing P (Q5)
    (∀ (k : ℕ) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
      (W : CartanGenerationWitness k) (F : FiniteGenerationNormalization k)
      (B : AnalyticGenerationNormalization k),
      IsGenerationInput a →
      HasSec5ExecutionTranscript P a E → IsCartanGenerationWitness P a W →
      IsLaunchFiniteSourceNormalization P a E F →
      IsLaunchAnalyticNormalization P a W B →
      StoredTupleAgreementStrictV2 a F B) ∧
    -- Branch 3b: finite-side N-jet uniqueness independent of analytic lift/transcript (Q4 / 6.3-B core)
    (∀ (k : ℕ) (a : GenerationInput k)
      (E₁ E₂ : Sec5ExecutionTranscript k)
      (F₁ F₂ : FiniteGenerationNormalization k),
      IsGenerationInput a →
      HasSec5ExecutionTranscript P a E₁ → HasSec5ExecutionTranscript P a E₂ →
      IsLaunchFiniteSourceNormalization P a E₁ F₁ →
      IsLaunchFiniteSourceNormalization P a E₂ F₂ →
      ∀ N p, p ∈ F₁.nearby ∩ F₂.nearby → ∀ s x, x ∈ StoredSkyCore s →
        F₁.X N p s =ᶠ[𝓝 x] F₂.X N p s)

end ProjectiveTwistorEinsteinGerms.Cards

end
