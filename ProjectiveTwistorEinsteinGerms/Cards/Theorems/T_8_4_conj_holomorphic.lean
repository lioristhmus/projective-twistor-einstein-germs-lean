module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Proposition 8.4, Block LR1: Holomorphicity, curvature, and free records under `conjMetric`

Establishes:
1. `conjMetric` is an involution on `MetricField`, `IsLorentzRealGerm g ↔ conjMetric g =ᶠ[𝓝 0] g`,
   and `recordConjPlus` / `recordConjMinus` are mutual inverses;
2. `y ↦ star (f (σ y))` preserves complex-analyticity at `σ x`, hence `conjMetric g` preserves
   analyticity, `IsMarkedEinsteinGerm` (with `star Λ`), and `IsMarkedNormalEinsteinOn` (with
   `star Λ` on the same ball);
3. free records depend only on the germ of `g` at `0`, and `conjMetric g` swaps and conjugates
   the free records at all orders `r` via `recordConjPlus` and `recordConjMinus`;
4. every `σ`-invariant marked Einstein germ satisfies `IsLorentzRealRecordPair Λ (U⁺) (U⁻)`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

def T_8_4_conj_holomorphic : Prop :=
  (∀ g : MetricField, conjMetric (conjMetric g) = g) ∧
  (∀ g : MetricField, IsLorentzRealGerm g ↔ conjMetric g =ᶠ[𝓝 (0 : Point)] g) ∧
  (∀ (r : ℕ) (U : Spinor.FreeMinus ℂ r), recordConjMinus r (recordConjPlus r U) = U) ∧
  (∀ (r : ℕ) (U : Spinor.FreePlus ℂ r), recordConjPlus r (recordConjMinus r U) = U) ∧
  (∀ (f : Point → ℂ) (x : Point), AnalyticAt ℂ f x →
    AnalyticAt ℂ (fun y => star (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma x)) ∧
  (∀ (g : MetricField) (x : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) →
    ∀ i j, AnalyticAt ℂ (fun y => conjMetric g y i j) (LorentzWavePair.sigma x)) ∧
  (∀ (Λ : ℂ) (g : MetricField),
    IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm (star Λ) (conjMetric g)) ∧
  (∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsMarkedNormalEinsteinOn (star Λ) (conjMetric g) ρ) ∧
  (∀ (Λ : ℂ) (g₁ g₂ : MetricField),
    g₁ =ᶠ[𝓝 (0 : Point)] g₂ →
    ∀ r : ℕ, germPlusRecord Λ g₁ r = germPlusRecord Λ g₂ r ∧
      germMinusRecord Λ g₁ r = germMinusRecord Λ g₂ r) ∧
  (∀ (Λ : ℂ) (g : MetricField),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) 0) → (g 0).det ≠ 0 →
    ∀ r : ℕ, germPlusRecord (star Λ) (conjMetric g) r =
        recordConjPlus r (germMinusRecord Λ g r) ∧
      germMinusRecord (star Λ) (conjMetric g) r =
        recordConjMinus r (germPlusRecord Λ g r)) ∧
  (∀ (Λ : ℂ) (g : MetricField),
    IsMarkedEinsteinGerm Λ g → IsLorentzRealGerm g →
    IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g))

end ProjectiveTwistorEinsteinGerms.Cards
