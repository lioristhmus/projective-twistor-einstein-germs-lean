module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Proposition 8.4, Block LR2: Evaluation-norm isometry of `𝔠` and bidirectional reality equivalence

Establishes:
1. componentwise characterization and evaluation-norm isometry of the antilinear record
   involution `𝔠` (`recordConjPlus` / `recordConjMinus`, preserving factorial bounds);
2. exact bidirectional reality equivalence on holomorphic Einstein germs:
   - pointwise in geodesic-normal coordinates:
     `IsLorentzRealGerm g ↔ IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g)`,
   - for arbitrary marked Einstein germs: forward implication, backward existence of a
     geodesic-normal `σ`-invariant fixed-mark isometric representative, and object-level
     equivalence.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

def T_8_4_record_reality_equiv : Prop :=
  (∀ (r : ℕ) (U : Spinor.FreeMinus ℂ r) (a : Fin (r + 4 + 1)) (j : Fin (r + 1)),
    Spinor.mixedComponent ℂ (r + 4) r a j (recordConjPlus r U) =
      star (Spinor.mixedComponent ℂ r (r + 4) j a U)) ∧
  (∀ (r : ℕ) (U : Spinor.FreePlus ℂ r) (j : Fin (r + 1)) (a : Fin (r + 4 + 1)),
    Spinor.mixedComponent ℂ r (r + 4) j a (recordConjMinus r U) =
      star (Spinor.mixedComponent ℂ (r + 4) r a j U)) ∧
  (∀ (r : ℕ) (U : Spinor.FreePlus ℂ r),
    residueEvNormMinus r (recordConjMinus r U) = residueEvNormPlus r U) ∧
  (∀ (r : ℕ) (U : Spinor.FreeMinus ℂ r),
    residueEvNormPlus r (recordConjPlus r U) = residueEvNormMinus r U) ∧
  (∀ Up : (r : ℕ) → Spinor.FreePlus ℂ r,
    ResidueFactorialPlus Up ↔ ResidueFactorialMinus (fun r => recordConjMinus r (Up r))) ∧
  (∀ Um : (r : ℕ) → Spinor.FreeMinus ℂ r,
    ResidueFactorialMinus Um ↔ ResidueFactorialPlus (fun r => recordConjPlus r (Um r))) ∧
  (∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ), IsMarkedNormalEinsteinOn Λ g ρ →
    (IsLorentzRealGerm g ↔
      IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g))) ∧
  (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    IsLorentzRealGerm g →
      IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g)) ∧
  (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g) →
      ∃ h : MetricField, ∃ ρ : ℝ,
        IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧
        IsLorentzRealGerm h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g) ∧
  (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ((∃ h : MetricField, IsMarkedEinsteinGerm Λ h ∧ IsLorentzRealGerm h ∧
        FixedMarkIsometric g h) ↔
      IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g)))

end ProjectiveTwistorEinsteinGerms.Cards
