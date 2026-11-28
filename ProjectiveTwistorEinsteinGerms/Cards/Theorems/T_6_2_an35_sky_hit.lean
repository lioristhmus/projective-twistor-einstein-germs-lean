module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

/-!
# Statement card: physical sky points lie in the hit overlap with the label chart (Section 6.2)

Shared by Supplier #10 (`AN49FactsOfReadsStmt`) and Supplier #9 (`AN49H7CoreStmt`).
Manuscript: `source/paper-v1.0/manuscript.md`, §4.2, §6.2 L1255–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Physical sky points for `‖x‖ < r / 5` and label norm `< 5 / 4` lie in the hit overlap
with the label chart, pointwise and on neighborhoods in both label and point variables. -/
def T_6_2_an35_sky_hit : Prop :=
  (∀ {g : MetricField} {F : Point → Matrix Index Index ℂ}
      {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}, IsHitFlowData g F γ ρ₀ R K T →
    ∀ {r Tm : ℝ}, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ {x : Point}, ‖x‖ < r / 5 → ∀ (A B : Bool) {z : ℂ × ℂ},
      ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      (skyBranch F γ Tm r x (skyChart A B z) (skyCoord A B z)).1 ∈
        hitOverlap F γ Tm r (skyChart A B z) (A, B)) ∧
  (∀ {g : MetricField} {F : Point → Matrix Index Index ℂ}
      {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}, IsHitFlowData g F γ ρ₀ R K T →
    ∀ {r Tm : ℝ}, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ {ι : Type} (e : ι ≃ Bool × Bool) {O₀ : ι → ι → Set (Fin 5 → ℂ)},
      (∀ k l, O₀ k l = hitOverlap F γ Tm r (e k) (e l)) →
    ∀ (j : ι) (A B : Bool), e j = (A, B) →
    ∀ {y : MPt}, ‖y‖ < r / 5 → ∀ {z : ℂ × ℂ}, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      (skyFamily F γ Tm r e y A B z).2 ∈ O₀ (skyFamily F γ Tm r e y A B z).1 j) ∧
  (∀ {g : MetricField} {F : Point → Matrix Index Index ℂ}
      {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}, IsHitFlowData g F γ ρ₀ R K T →
    ∀ {r Tm : ℝ}, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ {ι : Type} (e : ι ≃ Bool × Bool) {O₀ : ι → ι → Set (Fin 5 → ℂ)},
      (∀ k l, O₀ k l = hitOverlap F γ Tm r (e k) (e l)) →
    ∀ (j : ι) (A B : Bool), e j = (A, B) →
    ∀ {y : MPt}, ‖y‖ < r / 5 → ∀ {w : ℂ × ℂ}, ‖w.1‖ < 5 / 4 → ‖w.2‖ < 5 / 4 →
      ∀ᶠ w' in 𝓝 w, (skyFamily F γ Tm r e y A B (-w')).2 ∈
        O₀ (skyFamily F γ Tm r e y A B (-w')).1 j) ∧
  (∀ {g : MetricField} {F : Point → Matrix Index Index ℂ}
      {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}, IsHitFlowData g F γ ρ₀ R K T →
    ∀ {r Tm : ℝ}, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ {ι : Type} (e : ι ≃ Bool × Bool) {O₀ : ι → ι → Set (Fin 5 → ℂ)},
      (∀ k l, O₀ k l = hitOverlap F γ Tm r (e k) (e l)) →
    ∀ (j : ι) (A B : Bool), e j = (A, B) →
    ∀ (I : MPt → MPt) {x : MPt}, ContinuousAt I x → ‖I x‖ < r / 5 →
    ∀ {z : ℂ × ℂ}, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      ∀ᶠ x' in 𝓝 x, (skyFamily F γ Tm r e (I x') A B z).2 ∈
        O₀ (skyFamily F γ Tm r e (I x') A B z).1 j)

end ProjectiveTwistorEinsteinGerms.Cards
