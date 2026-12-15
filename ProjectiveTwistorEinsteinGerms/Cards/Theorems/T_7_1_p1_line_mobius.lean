module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_marking
public import Mathlib.Analysis.Analytic.Basic

/-!
# Möbius classification of reparametrizations of embedded `ℙ¹`s and implicit-function derivative lemma

Two reusable geometric lemmas for Proposition 7.1 (uniqueness of `g_+`, naturality of comparisons,
and existence/uniqueness of the root comparison `f_L`):
1. Any holomorphic map `σ₂ : ℙ¹ → Z_+` between embedded lines in a holomorphic threefold atlas
   whose image lies in `σ₁(ℙ¹)` is surjective onto `σ₁(ℙ¹)` and differs from `σ₁` by a Möbius
   transformation `B ∈ SL(2, ℂ)`, with `curveVel σ₂ false ζ = (B 0 0 + B 0 1 * ζ)⁻² • curveVel σ₁`.
2. Along a holomorphic family of lines `m₁(y)` with `m₁ 0` embedded, any holomorphic curve `γ(s)`
   with `γ(0) = m₁ 0 a₁ ζ₁` and `γ(s) ∈ m₁(g(s))` near `s = 0` (`g 0 = 0`, `g' 0 = v₁`) has
   `γ'(0) ≡ ∂_{v₁} m₁ (0, a₁, ζ₁)` modulo `curveVel (m₁ 0) a₁ ζ₁`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Möbius classification of reparametrizations between embedded `ℙ¹`s and implicit-function
derivative lemma along holomorphic line families. -/
def T_7_1_p1_line_mobius : Prop :=
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {σ₁ σ₂ : Bool → ℂ → ι × (Fin 3 → ℂ)},
    IsHoloAtlas 3 U O φ →
    (∀ a, IsAtlasHolOn O φ Set.univ (σ₁ a)) →
    (∀ a, IsAtlasHolOn O φ Set.univ (σ₂ a)) →
    IsLineEmbedding O φ σ₁ →
    IsLineEmbedding O φ σ₂ →
    (∀ a ζ, ∃ a' ζ', AtlasSame O φ (σ₂ a ζ) (σ₁ a' ζ')) →
    ∃ B : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ, B.det = 1 ∧
      (∀ a' ζ', ∃ a ζ, AtlasSame O φ (σ₂ a ζ) (σ₁ a' ζ')) ∧
      (∀ a ζ,
        let v := B.mulVec (p1LinearCoeff a ζ)
        (v 0 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ false (v 1 / v 0))) ∨
        (v 1 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ true (v 0 / v 1)))) ∧
      (∀ ζ i, let lam := B 0 0 + B 0 1 * ζ
        lam ≠ 0 →
        let w := (B 1 0 + B 1 1 * ζ) / lam
        AtlasInChart O (σ₁ false w) i →
        AtlasSame O φ (σ₂ false ζ) (σ₁ false w) ∧
        curveVel φ σ₂ false ζ i = (lam ^ 2)⁻¹ • curveVel φ σ₁ false w i)) ∧
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {m₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    {g : ℂ → MPt} {γ : ℂ → ι × (Fin 3 → ℂ)} {v₁ : MPt}
    {a₁ : Bool} {ζ₁ : ℂ} {i : ι},
    IsHoloAtlas 3 U O φ → IsOpen W → (0 : MPt) ∈ W →
    (∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => m₁ p.1 a p.2)) →
    IsLineEmbedding O φ (m₁ 0) →
    (∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ a' ζ', P1Same a ζ a' ζ' →
      AtlasSame O φ (m₁ y a ζ) (m₁ y a' ζ')) →
    AnalyticAt ℂ g 0 → g 0 = 0 → HasDerivAt g v₁ 0 →
    (∀ᶠ s in 𝓝 (0 : ℂ), AtlasInChart O (γ s) i) →
    AnalyticAt ℂ (fun s : ℂ => atlasCoord φ (γ s) i) 0 →
    AtlasSame O φ (γ 0) (m₁ 0 a₁ ζ₁) →
    (∀ᶠ s in 𝓝 (0 : ℂ), ∃ a' ζ', AtlasSame O φ (γ s) (m₁ (g s) a' ζ')) →
    AtlasInChart O (m₁ 0 a₁ ζ₁) i →
    ∃ t : ℂ,
      deriv (fun s : ℂ => atlasCoord φ (γ s) i) 0 =
        deriv (fun s : ℂ => atlasCoord φ (m₁ (s • v₁) a₁ ζ₁) i) 0 +
          t • curveVel φ (m₁ 0) a₁ ζ₁ i)

end ProjectiveTwistorEinsteinGerms.Cards
