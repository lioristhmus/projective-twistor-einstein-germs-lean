module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_projective_calibration
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- §8.1, 1567–1582. On the flat contact chart the Lie derivative scales the contact form
by the (w^0) partial derivative. The affine lifts have the asserted commutator, both as
tangent vectors and as derivations of holomorphic functions. For the same adapted Cauchy
matrix as D.9, the forward coordinate comes from its dual projective action. At the
identity normalization the inverse fiber translation has velocity minus the forward
point translation's derivative, which is the derivative of the matrix's upper off-diagonal entry.
For an identity contact family the same Cauchy lifts are mutual inverses as germs. Their
velocities on moving inputs and the derivative of inverse pullback recover the claimed generators. -/
def T_8_1_affine_operator_and_cauchy_translation : Prop :=
  (∀ (h : P9Pt → ℂ) (x v : P9Pt),
    p81ContactLieDerivative h x v = p9D 0 h x * p81ContactForm x v) ∧
  (∀ (U : Set P9Pt), IsOpen U →
    ∀ (h k χ ψ : P9Pt → ℂ),
      AnalyticOnNhd ℂ h U → AnalyticOnNhd ℂ k U →
      AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ ψ U →
      ∀ (p : P9Pt × ℂ), p.1 ∈ U →
        let V := p81AffineVector h χ
        let W := p81AffineVector k ψ
        let F := p81AffineVector (p9Bracket h k) (p81AffineBracketTranslation h k χ ψ)
        (fderiv ℂ W p (V p) - fderiv ℂ V p (W p) = F p) ∧
        ∀ f : P9Pt × ℂ → ℂ, AnalyticAt ℂ f p →
          p81AffineOperator h χ (p81AffineOperator k ψ f) p -
            p81AffineOperator k ψ (p81AffineOperator h χ f) p =
              p81AffineOperator (p9Bracket h k) (p81AffineBracketTranslation h k χ ψ) f p) ∧
  (∀ (φ : ℂ → P9Pt → P9Pt) (si sj : ℂ → P9Pt → P57State ℂ)
      (B : ℂ → P9Pt → P57Matrix ℂ) (c : ℂ → P9Pt → ℂˣ) (z : P9Pt),
    let T := fun s => p57Adapt (φ s) (si s) (sj s) (B s) z
    let b := fun s => T s 0 1
    let C := fun s => (c s z : ℂ)
    let K := fun s => p57AffineMap (φ s) (c s)
      (fun w => p57Translation (p57Adapt (φ s) (si s) (sj s) (B s) w 0 1) (c s w))
    let a := fun s => (K s (z, 0)).2
    let χ := deriv (fun s => -(C s) * a s) 0
    (∀ᶠ s in 𝓝 (0 : ℂ),
      (B s z).mulVec (p57Column (sj s z)) = p57Column (si s (φ s z)) ∧
        (B s z).det = C s) →
    DifferentiableAt ℂ b 0 → DifferentiableAt ℂ C 0 →
    C 0 = 1 → a 0 = 0 →
    (∀ᶠ s in 𝓝 (0 : ℂ), a s = -(b s) / C s ∧ ∀ τj τi : ℂ,
      (p57ProjectiveChart (T s) τj τi ↔ τi = (K s (z, τj)).2) ∧
      (τi = (K s (z, τj)).2 ↔ τj = -(C s) * a s + C s * τi)) ∧
    χ = -deriv a 0 ∧ χ = deriv b 0) ∧
  (∀ (h : P9Pt → ℂ) (φ : ℂ → P9Pt → P9Pt) (si sj : ℂ → P9Pt → P57State ℂ)
      (B : ℂ → P9Pt → P57Matrix ℂ) (c : ℂ → P9Pt → ℂˣ) (z : P9Pt),
    let T := fun s y => p57Adapt (φ s) (si s) (sj s) (B s) y
    let b := fun s y => T s y 0 1
    let C := fun s y => (c s y : ℂ)
    let a := fun s y => p57Translation (b s y) (c s y)
    let K := fun s => p57AffineMap (φ s) (c s) (a s)
    let χ := fun y => deriv (fun s => b s y) 0
    let p₀ := (z, (0 : ℂ))
    AnalyticAt ℂ h z →
    AnalyticAt ℂ (fun p : P9Pt × ℂ => φ p.2 p.1) p₀ →
    AnalyticAt ℂ (fun p : P9Pt × ℂ => b p.2 p.1) p₀ →
    AnalyticAt ℂ (fun p : P9Pt × ℂ => C p.2 p.1) p₀ →
    (∀ᶠ y in 𝓝 z, φ 0 y = y ∧ C 0 y = 1 ∧ a 0 y = 0 ∧
      HasDerivAt (fun s => φ s y) (-p81ContactVector h y) 0) →
    (∀ᶠ p in 𝓝 p₀,
      (B p.2 p.1).mulVec (p57Column (sj p.2 p.1)) =
        p57Column (si p.2 (φ p.2 p.1)) ∧
      (B p.2 p.1).det = C p.2 p.1 ∧
      ∀ v : P9Pt, p81ContactForm (φ p.2 p.1) (fderiv ℂ (φ p.2) p.1 v) =
        C p.2 p.1 * p81ContactForm p.1 v) →
    HasDerivAt (fun s => C s z) (-p9D 0 h z) 0 ∧
    HasDerivAt (fun s => a s z) (-χ z) 0 ∧
    AnalyticAt ℂ χ z ∧
    ∃ q : P9Pt × ℂ → P9Pt,
      let J := fun s (p : P9Pt × ℂ) =>
        let y := q (p.1, s)
        (y, b s y + C s y * p.2)
      (∀ᶠ p in 𝓝 p₀, ∀ τ : ℂ,
        p57ProjectiveChart (T p.2 p.1) τ (K p.2 (p.1, τ)).2 ∧
        J p.2 (K p.2 (p.1, τ)) = (p.1, τ) ∧
        K p.2 (J p.2 (p.1, τ)) = (p.1, τ)) ∧
      (∀ (τ : ℂ) (γ : ℂ → P9Pt × ℂ) (v : P9Pt × ℂ),
        γ 0 = (z, τ) → HasDerivAt γ v 0 →
        HasDerivAt (fun s => K s (γ s)) (v - p81AffineVector h χ (z, τ)) 0 ∧
        HasDerivAt (fun s => J s (γ s)) (v + p81AffineVector h χ (z, τ)) 0) ∧
      ∀ (τ : ℂ) (f : P9Pt × ℂ → ℂ), AnalyticAt ℂ f (z, τ) →
        HasDerivAt (fun s => f (J s (z, τ))) (p81AffineOperator h χ f (z, τ)) 0)

end ProjectiveTwistorEinsteinGerms.Cards
