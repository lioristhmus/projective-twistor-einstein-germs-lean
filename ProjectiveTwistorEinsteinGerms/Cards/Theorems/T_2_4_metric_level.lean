module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields

/-- Theorem 2.4, metric level ("recover every marked holomorphic Einstein germ").
For every numerical `Λ`, the decoder `g ↦ (F₂[U⁺(g)], F₋₆[U⁻(g)])` from marked holomorphic
Einstein germs with `Ric = Λ g` to the original input `𝒜_Λ` satisfies:
(1) realization: every original analytic pair is the input of some marked Einstein germ,
whose free records satisfy the factorial bound of Theorem 3.1;
(2) every marked Einstein germ has factorially bounded free records, and its decoded
input is an actual original analytic pair on some standard neighborhood;
(3) two marked Einstein germs with the same decoded input class are fixed-mark isometric;
(4) fixed-mark isometric marked Einstein germs have the same free records.
There is no restriction on chirality, algebraic type or `Λ` (including `Λ = 0`). -/
def T_2_4_metric_level : Prop :=
  ∀ Λ : ℂ,
    (∀ a : OriginalInputRep, IsOriginalInput a →
      ∃ g : MetricField, IsMarkedEinsteinGerm Λ g ∧
        ResidueFactorialPlus (germPlusRecord Λ g) ∧
        ResidueFactorialMinus (germMinusRecord Λ g) ∧
        ∃ δ ρ : ℝ, IsOriginalInput (germInput Λ g δ ρ) ∧
          OriginalInputEquiv (germInput Λ g δ ρ) a) ∧
    (∀ g : MetricField, IsMarkedEinsteinGerm Λ g →
      ResidueFactorialPlus (germPlusRecord Λ g) ∧
        ResidueFactorialMinus (germMinusRecord Λ g) ∧
        ∃ δ ρ : ℝ, IsOriginalInput (germInput Λ g δ ρ)) ∧
    (∀ g h : MetricField, IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
      ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ, IsOriginalInput (germInput Λ g δ₁ ρ₁) →
        IsOriginalInput (germInput Λ h δ₂ ρ₂) →
        OriginalInputEquiv (germInput Λ g δ₁ ρ₁) (germInput Λ h δ₂ ρ₂) →
          FixedMarkIsometric g h) ∧
    (∀ g h : MetricField, IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
      FixedMarkIsometric g h →
        germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h)

end ProjectiveTwistorEinsteinGerms.Cards
