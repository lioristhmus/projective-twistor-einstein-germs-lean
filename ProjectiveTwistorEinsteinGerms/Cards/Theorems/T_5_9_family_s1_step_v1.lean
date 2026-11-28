module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Family-Uniform S-1 Step Supply (Block I-A, Card A3)

Statement card asserting the family-uniform S-1 step on a precompact open subset `V' ⊆ closure V' ⊆ V`:
given `IsP59RepairPresentation P`, `IsGenerationInput a`, and `IsFamilyUniformStageData` at stage `N`
on `V`, produces a uniform paired tube `(δ_t, r_t)` (`0 < δ_t ≤ δ`, `1 < r_t ≤ R`, `r_t < 3`) and
families `zeroLift, trial : GenerationParam k → GenerationStage (N + 1)`,
`D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ` satisfying:
- `IsFamilyUniformContactData P V' δ_t r_t trial`;
- `logCoeff` restriction to stage `N`;
- at `N = 0`, `D_trial p = 0` and exact incoming initial Hamiltonians;
- fiberwise `Sec5StepRepair P a p (S p).1` for every `p ∈ V'`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Set
open scoped Topology

def T_5_9_family_s1_step_v1 : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S : GenerationParam k → GenerationStage N × SourceStageReadout},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    IsOpen V' → IsCompact (closure V') → closure V' ⊆ V →
    IsFamilyUniformStageData P a V δ R rPt rDir η S →
    ∃ (δ_t r_t : ℝ)
      (zeroLift trial : GenerationParam k → GenerationStage (N + 1))
      (D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
      0 < δ_t ∧ δ_t ≤ δ ∧ 1 < r_t ∧ r_t ≤ R ∧ r_t < 3 ∧
      IsFamilyUniformContactData P V' δ_t r_t trial ∧
      (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ N,
        (trial p).logCoeff i j t z = (S p).1.logCoeff i j t z) ∧
      (N = 0 → ∀ p ∈ V', D_trial p = 0 ∧
        (∀ z ∈ (trial p).overlap (false, false) (true, false),
          (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
        (∀ z ∈ (trial p).overlap (false, false) (false, true),
          (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z)) ∧
      ∀ p ∈ V',
        Sec5StepRepair P a p (S p).1
          ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
            zeroLift p, trial p, sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩

end ProjectiveTwistorEinsteinGerms.Cards
