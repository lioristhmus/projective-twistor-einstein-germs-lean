module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Parent-buffered Volterra roundtrips and full-degree normalized three-edge
module associator. One central comparison `(M, MI)` and one Volterra evolution
pair `(S, SI)` are used for every occurrence of the `02` edge; a middle forward
window recovers the guarded inverse on the smaller source, and the same original
operator associator yields the exact normalized three-edge module equality at
every integer degree. -/
def T_h_3_normalized_fixed_volterra_on_parents_v1 : Prop :=
  ∀ (V₀' Vₘ V₀ V₁ V₂' Vₛ V₂ : Set G1Q)
    (r₀' s₀' rₘ sₘ r₀ s₀ r₁ s₁ r₂' s₂' rₛ sₛ r₂ s₂ : ℝ)
    (N₀ Nₛ : Set F1PhasePt) (φ₀₁ φ₁₂ φ₀₂ φInv : F1ZSym → F1ZSym)
    (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : F1PhasePt → F1PhasePt)
    (C : F1ZSym) (T₀₁ T₁₂ M MI : ℤ → G1ModForm → G1ModForm)
    (S SI : G1ModForm → G1ModForm) (p : G1ModPt) (q : G1Q)
    (k s₀₁ s₁₂ s₀₂ : ℂ),
    IsOpen V₀' → IsOpen Vₘ → IsOpen V₀ →
    V₀' ⊆ Vₘ → Vₘ ⊆ V₀ → IsOpen V₁ →
    IsOpen V₂' → IsPreconnected V₂' → V₂'.Nonempty →
    IsOpen Vₛ → V₂' ⊆ Vₛ → Vₛ ⊆ V₂ →
    IsOpen V₂ →
    0 < r₀' → 0 < s₀' → r₀' ≤ r₀ → s₀' ≤ s₀ →
    0 < rₘ → 0 < sₘ → 0 < r₁ → 0 < s₁ →
    0 < r₂' → 0 < s₂' → r₂' ≤ r₂ → s₂' ≤ s₂ →
    0 < rₛ → 0 < sₛ →
    p ∈ g1ConeDom V₀' → q ∈ V₁ →
    k ≠ 0 →
    Φ₀₁ (![0, p.1 0, p.1 1], ![1, 0, 0]) = (![0, q 0, q 1], ![k, 0, 0]) →
    s₀₁ ≠ 0 → s₁₂ ≠ 0 → s₀₁ * s₁₂ = s₀₂ →
    let U₀ := g1Tube V₀ r₀ s₀
    let Uₘ := g1Tube Vₘ rₘ sₘ
    let U₁ := g1Tube V₁ r₁ s₁
    let U₂' := g1Tube V₂' r₂' s₂'
    let Uₛ := g1Tube Vₛ rₛ sₛ
    let U₂ := g1Tube V₂ r₂ s₂
    let W₀' := g1ConeDom V₀'
    let W₀ := g1ConeDom V₀
    let Wₘ := g1ConeDom Vₘ
    let W₁ := g1ConeDom V₁
    let W₂' := g1ConeDom V₂'
    let Wₛ := g1ConeDom Vₛ
    let W₂ := g1ConeDom V₂
    let Guard := fun (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
        (φ : F1ZSym → F1ZSym) (τ : ℤ → G1ModForm → G1ModForm) =>
        (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
          g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ d f) (τ d g)) ∧
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ d f)) ∧
        (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
          g1ModEqOn W_tgt (τ d (g1ModAdd f g)) (g1ModAdd (τ d f) (τ d g))) ∧
        (∀ d c f, g1ModIsAnalytic d W_src f →
          g1ModEqOn W_tgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f))) ∧
        (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
          g1ModEqOn W_tgt (τ (m + d) (g1Act m P f)) (g1Act m (φ P) (τ d f)))
    let T₀₂ := fun d f => S (M d f)
    let R₀₂ := fun d f => MI d (SI f)
    (IsOpen U₀ ∧ f1IsConic U₀ ∧ U₀ ⊆ N₀) →
    (IsOpen Uₛ ∧ f1IsConic Uₛ ∧ Uₛ ⊆ Nₛ) →
    f1IsLocalOpMap U₁ N₀ φ₀₁ (fun F p => F (Φ₀₁ p)) →
    f1IsLocalOpMap U₂ U₁ φ₁₂ (fun F p => F (Φ₁₂ p)) →
    f1IsLocalOpMap U₂ N₀ φ₀₂ (fun F p => F (Φ₀₂ p)) →
    f1IsLocalOpMap N₀ U₂' φInv (fun F p => F (ΦInv p)) →
    (∀ m P, f1ZIsAnalytic m U₂ P → f1ZEqOn U₂' (φInv (φ₀₂ P)) P) →
    (∀ m P, f1ZIsAnalytic m N₀ P → f1ZIsAnalytic m Nₛ (φInv P) ∧
      f1ZEqOn Uₘ (φ₀₂ (φInv P)) P) →
    f1ZIsAnalytic 0 N₀ C → f1FirstUnitClass N₀ C →
    f1ZEqOn N₀ (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne →
    f1ZEqOn N₀ (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne →
    (∀ m P, f1ZIsAnalytic m U₂ P →
      f1ZEqOn N₀ (φ₀₁ (φ₁₂ P))
        (f1ZProd m 0 (f1ZProd 0 m C (φ₀₂ P)) (f1ZAdjoint 0 C))) →
    Guard U₁ W₁ W₀ φ₀₁ T₀₁ →
    Guard U₂ W₂ W₁ φ₁₂ T₁₂ →
    Guard U₂ W₂ W₀ φ₀₂ T₀₂ →
    (∀ d f, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' (M d f)) →
    (∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
      g1ModEqOn W₂' f g → g1ModEqOn W₂' (M d f) (M d g)) →
    (∀ d c f, g1ModIsAnalytic d W₂' f →
      g1ModEqOn W₂' (M d (g1ModSmul c f)) (g1ModSmul c (M d f))) →
    (∀ f g, g1ModEqOn W₂' f g → g1ModEqOn W₀' (S f) (S g)) →
    (∀ d c f, g1ModIsAnalytic d W₂' f →
      g1ModEqOn W₀' (S (g1ModSmul c f)) (g1ModSmul c (S f))) →
    Guard Nₛ Wₛ Wₘ φ₀₂ T₀₂ →
    (∀ d f, g1ModIsAnalytic d Wₛ f → g1ModIsAnalytic d Wₛ (M d f) ∧ g1ModIsAnalytic d Wₛ (MI d f) ∧
      g1ModEqOn Wₛ (MI d (M d f)) f ∧ g1ModEqOn Wₛ (M d (MI d f)) f) →
    (∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
      g1ModEqOn W₂' f g → g1ModEqOn W₂' (MI d f) (MI d g)) →
    (∀ d f g, g1ModIsAnalytic d Wₛ f → g1ModIsAnalytic d Wₛ g →
      g1ModEqOn Wₛ f g → g1ModEqOn Wₘ (S f) (S g)) →
    (∀ d f, g1ModIsAnalytic d W₀ f → g1ModIsAnalytic d Wₛ (SI f)) →
    (∀ d f, g1ModIsAnalytic d Wₛ f →
      g1ModIsAnalytic d W₂' (SI (S f)) ∧ g1ModEqOn W₂' (SI (S f)) f) →
    (∀ d f, g1ModIsAnalytic d W₀ f → g1ModEqOn Wₘ (S (SI f)) f) →
    (∀ d f g, g1ModIsAnalytic d Wₘ f → g1ModIsAnalytic d Wₘ g →
      g1ModEqOn Wₘ f g → g1ModEqOn W₂' (R₀₂ d f) (R₀₂ d g)) →
    let e₀₁ := g3LeadingCoeff (T₀₁ 0) p
    let e₁₂ := g3LeadingCoeff (T₁₂ 0) (q, 1)
    let e₀₂ := g3LeadingCoeff (T₀₂ 0) p
    e₀₁ ≠ 0 → e₁₂ ≠ 0 → e₀₂ ≠ 0 →
    let τ₀₁ := fun d f => g1ModSmul (s₀₁ / e₀₁) (T₀₁ d f)
    let τ₁₂ := fun d f => g1ModSmul (s₁₂ / e₁₂) (T₁₂ d f)
    let τ₀₂ := fun d f => g1ModSmul (s₀₂ / e₀₂) (T₀₂ d f)
    ∀ d f, g1ModIsAnalytic d W₂ f →
      g1ModEqOn W₀' (τ₀₁ d (τ₁₂ d f)) (g3ActDeg0 C (τ₀₂ d f))

end ProjectiveTwistorEinsteinGerms.Cards
