module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Proposition 8.4, Block LR3b-2: Real Lorentzian generation from free records and Čech classes

Establishes the real-generation half of Proposition 8.4 for ALL real `Λ : ℝ` (including
`Λ = 0`, all Weyl types, no Weyl determinant or `Λ⁻¹`):
1. from any factorially bounded positive free record `U⁺` (`U⁻ = 𝔠(U⁺)`), constructs an
   independent real-analytic marked Lorentzian Einstein four-germ `gR` and its
   geodesic-normal `σ`-invariant complexification `g` realizing `(U⁺, 𝔠(U⁺))` and a
   `𝔠`-fixed original Čech input;
2. from any `𝔠`-fixed original Čech input class `a` (`IsLorentzRealInput a`), constructs an
   independent real-analytic marked Lorentzian Einstein four-germ `gR` and its
   geodesic-normal `σ`-invariant complexification `g` whose decoded Čech input is
   cohomologous to `a`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

def T_8_4_prop84_generation : Prop :=
  (∀ (Λ : ℝ) (Up : (r : ℕ) → Spinor.FreePlus ℂ r), ResidueFactorialPlus Up →
    ∃ gR : RealMetricField, ∃ g : MetricField, ∃ ρ : ℝ,
      IsMarkedRealLorentzEinsteinGerm Λ gR ∧
      IsMarkedEinsteinGerm (Λ : ℂ) g ∧
      IsMarkedNormalEinsteinOn (Λ : ℂ) g ρ ∧
      IsComplexificationOf g gR ∧
      restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR ∧
      germPlusRecord (Λ : ℂ) g = Up ∧
      germMinusRecord (Λ : ℂ) g = (fun r => recordConjMinus r (Up r)) ∧
      ∃ δ₀ ρ₀ : ℝ,
        IsOriginalInput (germInput (Λ : ℂ) g δ₀ ρ₀) ∧
        IsLorentzRealInput (germInput (Λ : ℂ) g δ₀ ρ₀)) ∧
  (∀ (Λ : ℝ) (a : OriginalInputRep), IsLorentzRealInput a →
    ∃ gR : RealMetricField, ∃ g : MetricField, ∃ ρ : ℝ,
      IsMarkedRealLorentzEinsteinGerm Λ gR ∧
      IsMarkedEinsteinGerm (Λ : ℂ) g ∧
      IsMarkedNormalEinsteinOn (Λ : ℂ) g ρ ∧
      IsComplexificationOf g gR ∧
      restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR ∧
      ∃ δ₀ ρ₀ : ℝ,
        IsOriginalInput (germInput (Λ : ℂ) g δ₀ ρ₀) ∧
        OriginalInputEquiv (germInput (Λ : ℂ) g δ₀ ρ₀) a)

end ProjectiveTwistorEinsteinGerms.Cards
