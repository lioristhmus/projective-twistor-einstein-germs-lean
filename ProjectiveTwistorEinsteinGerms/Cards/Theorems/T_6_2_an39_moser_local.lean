module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

/-!
# Statement card: AN39 local Moser analyticity group (`an37_moserLocal`, Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1249–1269.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Pointwise analyticity of the stored Moser maps, differentiability of the Moser multiplier,
and differentiability of the witness ray contact form (`an37_moserLocal`). -/
def T_6_2_an39_moser_local : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k},
    IsCartanGenerationWitness P a W →
    ∀ {p : GenerationParam k}, p ∈ a.base → ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
      (∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s) →
      p ∈ B.nearby → ε ∈ Metric.closedBall (0 : ℂ) B.Tc →
    ∀ (i : K5Chart) {z : P9Pt},
      (∀ q, z ∈ B.D.parent (.moser i false q)) →
      (∀ q, storedMoser (B.Y p ε) i false z ∈ B.D.parent (.moser i true q)) →
      z ∈ B.D.parent (.moserMultiplier i false) →
      AnalyticAt ℂ (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart i)
        (storedMoser (B.Y p ε) i false z) →
      AnalyticAt ℂ (storedMoser (B.Y p ε) i false) z ∧
      AnalyticAt ℂ (storedMoser (B.Y p ε) i true) (storedMoser (B.Y p ε) i false z) ∧
      DifferentiableAt ℂ (fun z' : P9Pt => (B.Y p ε) (.moserMultiplier i false) z') z ∧
      DifferentiableAt ℂ (generationRayForms (W.ray p ε) i) (storedMoser (B.Y p ε) i false z)

end ProjectiveTwistorEinsteinGerms.Cards
