module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Fixed-Rule Family-Uniform S-1 Step Supply (`T_5_9_fixed_rule_s1_step_v1`)

Pure statement card (zero `T_*`/`C_*`/`S_*` imports).
Upgrades `T_5_9_family_s1_step_v1` by exporting the two fixed-trial-rule `zeroLift` properties
already built by the S-1 construction (`HasFixedRuleSec5Transcript` clauses for `zeroLift`):
1. at `N = 0`, `(zeroLift p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z` on every
   independent pair `(i, j)` and `z ∈ (trial p).overlap j i` (both for `k = 0` and bounded families);
2. at every `N`, `(zeroLift p).point i j` is `JetHolomorphicOn (N + 1)` with flat `ε = 0` residue
   `k5Transition i j z` on `(trial p).overlap i j`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Set
open scoped Topology

def T_5_9_fixed_rule_s1_step_v1 : Prop :=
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
          (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) ∧
        (∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i,
          (zeroLift p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z)) ∧
      (∀ p ∈ V', ∀ i j,
        (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (zeroLift p).point i j z q)
          ((trial p).overlap i j)) ∧
        ∀ z ∈ (trial p).overlap i j,
          (fun q => residue (N + 1) ((zeroLift p).point i j z q)) = k5Transition i j z) ∧
      ∀ p ∈ V',
        Sec5StepRepair P a p (S p).1
          ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
            zeroLift p, trial p, sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩

end ProjectiveTwistorEinsteinGerms.Cards
