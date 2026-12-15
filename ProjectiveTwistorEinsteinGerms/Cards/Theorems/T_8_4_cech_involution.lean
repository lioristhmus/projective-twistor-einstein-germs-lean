module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Proposition 8.4, Block LR3a: Čech transfer of the antilinear involution `𝔠`

Establishes the transfer of the free-record involution `𝔠` (`recordConjPlus` /
`recordConjMinus`) to original Čech input pairs via Theorem 3.1:
1. totality, symmetry (involutivity), congruence under `OriginalInputEquiv`, uniqueness up
   to `OriginalInputEquiv`, and fixed-point characterization `IsInputConj a a ↔ IsLorentzRealInput a`;
2. compatibility with `germInput` and `conjMetric`;
3. equivalence-relation properties of `OriginalInputEquiv` for downstream assembly.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

def T_8_4_cech_involution : Prop :=
  (∀ a : OriginalInputRep, IsOriginalInput a → ∃ b : OriginalInputRep, IsInputConj a b) ∧
  (∀ a b : OriginalInputRep, IsInputConj a b → IsInputConj b a) ∧
  (∀ a a' b b' : OriginalInputRep,
    IsOriginalInput a' → IsOriginalInput b' →
    OriginalInputEquiv a a' → OriginalInputEquiv b b' →
    IsInputConj a b → IsInputConj a' b') ∧
  (∀ a b₁ b₂ : OriginalInputRep,
    IsInputConj a b₁ → IsInputConj a b₂ → OriginalInputEquiv b₁ b₂) ∧
  (∀ a : OriginalInputRep, IsInputConj a a ↔ IsLorentzRealInput a) ∧
  (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∃ δ ρ : ℝ,
      IsOriginalInput (germInput Λ g δ ρ) ∧
      IsOriginalInput (germInput (star Λ) (conjMetric g) δ ρ) ∧
      IsInputConj (germInput Λ g δ ρ) (germInput (star Λ) (conjMetric g) δ ρ)) ∧
  (∀ (Λ : ℂ) (g : MetricField) (δ ρ : ℝ),
    IsMarkedEinsteinGerm Λ g → IsOriginalInput (germInput Λ g δ ρ) →
    (IsLorentzRealInput (germInput Λ g δ ρ) ↔
      ∀ r : ℕ, germMinusRecord Λ g r = recordConjMinus r (germPlusRecord Λ g r))) ∧
  (∀ a : OriginalInputRep, IsOriginalInput a → OriginalInputEquiv a a) ∧
  (∀ a b : OriginalInputRep, OriginalInputEquiv a b → OriginalInputEquiv b a) ∧
  (∀ a b c : OriginalInputRep,
    OriginalInputEquiv a b → OriginalInputEquiv b c → OriginalInputEquiv a c)

end ProjectiveTwistorEinsteinGerms.Cards
