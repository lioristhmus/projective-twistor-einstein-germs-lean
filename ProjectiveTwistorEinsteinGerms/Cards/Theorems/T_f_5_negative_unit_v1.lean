module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Lemma F.5 Negative-Order Analytic Unit Evolution (`T_f_5_negative_unit_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
Clause (7) of `T_f_4_analytic_transport_and_unit_v1` (Lemma F.5: `eq:gg-op-negative-unit-bound`,
joint holomorphy, `C' = R C`, `C(0) = 1`, analytic inverse `B' = -B R`, uniqueness, unitarity
under `R^* = -R`, and concrete nontrivial witness).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Lemma F.5: negative-order analytic unit evolution `C' = R C`, `C(0) = 1`, uniform Gevrey-1
bound `eq:gg-op-negative-unit-bound`, uniqueness, inverse, unitarity, and witness. -/
def T_f_5_negative_unit_v1 : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E) (U K : Set F1PhasePt)
      (R : ℂ → E → F1DropSym) (δ rP M_R A_R D_R : ℝ),
      f4IsStarTimeDom D_t → 0 ≤ T → S_t ⊆ D_t → (∀ t ∈ S_t, ‖t‖ ≤ T) →
      (∀ t ∈ S_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t) →
      IsOpen Ω_μ → S ⊆ Ω_μ → IsOpen U → 0 < δ → 0 < rP →
      0 ≤ M_R → 0 < A_R → max 1 (max A_R (Real.exp 1 * (3 / rP) / δ)) ≤ D_R →
      f4Thicken (f4Thicken K δ 0) 0 rP ⊆ U →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun x : ℂ × E × F1PhasePt => R x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U)) →
      (∀ t ∈ S_t, ∀ μ ∈ S, ∀ l : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 rP,
        ‖R t μ l z.1 z.2‖ ≤ M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ)) →
      ∀ t ∈ S_t, ∀ μ ∈ S, ∀ q ∈ K, ∀ r : ℕ,
        ‖f4NegUnitDrop (fun τ => R τ μ) t r q.1 q.2‖ ≤ f4NegUnitBound M_R D_R T r) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U : Set F1PhasePt) (R : ℂ → E → F1ZSym),
      f4IsStarTimeDom D_t →
      f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => R x.1 x.2) →
      let C : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
      let B : ℂ → E → F1ZSym := fun t μ => f4NegUnitInvZ (fun τ => R τ μ) t
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => C x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => B x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ,
        f1FirstUnitClass U (C t μ) ∧ f1FirstUnitClass U (B t μ) ∧
        f1ZEqOn U (f1ZProd 0 0 (B t μ) (C t μ)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (C t μ) (B t μ)) f1ZOne) ∧
      (∀ μ ∈ Ω_μ, f1ZEqOn U (C 0 μ) f1ZOne ∧ f1ZEqOn U (B 0 μ) f1ZOne) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
        HasDerivAt (fun τ => C τ μ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C t μ) d q.1 q.2) t ∧
        HasDerivAt (fun τ => B τ μ d q.1 q.2) (-(f1ZProd 0 (-1) (B t μ) (R t μ) d q.1 q.2)) t) ∧
      (∀ μ ∈ Ω_μ, ∀ C' : ℂ → F1ZSym,
        f4FamilyIsFormalAnalytic 0 D_t U C' → f1ZEqOn U (C' 0) f1ZOne →
        (∀ t ∈ D_t, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
          HasDerivAt (fun τ => C' τ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C' t) d q.1 q.2) t) →
        ∀ t ∈ D_t, f1ZEqOn U (C' t) (C t μ)) ∧
      (∀ μ ∈ Ω_μ,
        (∀ t ∈ D_t, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) →
        ∀ t ∈ D_t,
          f1ZEqOn U (f1ZAdjoint 0 (C t μ)) (B t μ) ∧
          f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
          f1ZEqOn U (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne)) ∧
  (∃ (D_t : Set ℂ) (Ω_μ : Set ℂ) (U : Set F1PhasePt) (R : ℂ → ℂ → F1ZSym),
      f4IsStarTimeDom D_t ∧
      f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => R x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) ∧
      (1 : ℂ) ∈ D_t ∧ (1 : ℂ) ∈ Ω_μ ∧
      ∃ q ∈ U, f4NegUnitZ (fun τ => R τ 1) 1 (-1) q.1 q.2 ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards
