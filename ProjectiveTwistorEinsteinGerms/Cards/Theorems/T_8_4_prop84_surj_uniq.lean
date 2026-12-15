module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Proposition 8.4, Block LR3b-1: Surjectivity and fixed-mark uniqueness on Lorentzian Einstein germs

Establishes the surjectivity and uniqueness/invariance halves of Proposition 8.4 for ALL real
`Λ : ℝ` (including `Λ = 0`, all Weyl types, no Weyl determinant or `Λ⁻¹`):
1. every independent real-analytic marked Lorentzian Einstein four-germ
   `IsMarkedRealLorentzEinsteinGerm Λ gR` admits a Lorentz-real complexification `g` whose
   free records are factorially bounded and `𝔠`-real (`IsLorentzRealRecordPair`), and whose
   Čech input is `𝔠`-fixed (`IsLorentzRealInput`);
2. two real-analytic marked Lorentzian Einstein four-germs are `RealFixedMarkIsometric` if
   and only if their positive free records coincide (`germPlusRecord`), equivalently if and
   only if their decoded original Čech inputs are cohomologous (`OriginalInputEquiv`).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

def T_8_4_prop84_surj_uniq : Prop :=
  (∀ (Λ : ℝ) (gR : RealMetricField), IsMarkedRealLorentzEinsteinGerm Λ gR →
    ∃ g : MetricField,
      IsMarkedEinsteinGerm (Λ : ℂ) g ∧
      IsComplexificationOf g gR ∧
      restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR ∧
      ResidueFactorialPlus (germPlusRecord (Λ : ℂ) g) ∧
      ResidueFactorialMinus (germMinusRecord (Λ : ℂ) g) ∧
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ∧
      ∃ δ₀ ρ₀ : ℝ,
        IsOriginalInput (germInput (Λ : ℂ) g δ₀ ρ₀) ∧
        IsLorentzRealInput (germInput (Λ : ℂ) g δ₀ ρ₀)) ∧
  (∀ (Λ : ℝ) (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField),
    IsMarkedRealLorentzEinsteinGerm Λ gR₁ →
    IsMarkedRealLorentzEinsteinGerm Λ gR₂ →
    IsComplexificationOf g₁ gR₁ →
    IsComplexificationOf g₂ gR₂ →
    (RealFixedMarkIsometric gR₁ gR₂ ↔
      germPlusRecord (Λ : ℂ) g₁ = germPlusRecord (Λ : ℂ) g₂) ∧
    (∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
      IsOriginalInput (germInput (Λ : ℂ) g₁ δ₁ ρ₁) →
      IsOriginalInput (germInput (Λ : ℂ) g₂ δ₂ ρ₂) →
      (RealFixedMarkIsometric gR₁ gR₂ ↔
        OriginalInputEquiv (germInput (Λ : ℂ) g₁ δ₁ ρ₁) (germInput (Λ : ℂ) g₂ δ₂ ρ₂))))

end ProjectiveTwistorEinsteinGerms.Cards
