module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_obs_and_i1_v1

/-!
# Proposition 9.3: Contact-Local Optical Bundle Obstruction (`T_9_3_contact_local_optical_obstruction_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing Proposition 9.3
(manuscript L1847–1877):
1. Every complex Lie algebra homomorphism `sp_4(ℂ) → gl_2(ℂ)` is identically zero (`sp_4(ℂ)`
   is simple of dimension 10 while `dim gl_2(ℂ) = 4`).
2. `Sp_4(ℂ)` acts transitively on `H \ {0}`.
3. Exact symmetric Darboux contact bracket identity (`eq:gg-contact-isotropy-bracket`):
   `{z^a ℓ, z^b m} = c z^{a+b} + ((b - a)/2) z^{a+b-1} ℓ m` for horizontal linear forms `ℓ, m`
   with `c = {ℓ, m}_ω`, and nonzero pairing `{q_1, p_1}_ω = 1`.
4. Every Lie algebra homomorphism `ρ : 𝔤_0 / 𝔤_{>N} → gl_2(ℂ)` (`N ≥ 2`) vanishes on
   `sp_4(ℂ) ⊆ Sym^2 H^*`, on every horizontal module `z^a Sym^d H^*` (`d > 0`), and on every
   pure power `z^k` (`k ≥ 2`, `2k ≤ N`), hence factors through contact dilation `ℂ · z`.
5. Every holomorphic representation `Φ : ℂ^* → GL_2(ℂ)` splits as integer contact-line
   characters `L^a ⊕ L^b`; matching Chern classes with `𝒪 ⊕ 𝒪(1, 1)` on `Q = ℙ^1 × ℙ^1` forces
   `a + b = 1` and `2 a b = 0` (`{a, b} = {0, 1}`), producing a nonzero `Φ`-invariant fiber vector.
6. Integrating flat `Hess_0 σ = 0` on `Metric.ball 0 R` (`R > 0`) classifies all whole-neighborhood
   flat optical sections as `σ(x) = A + B_a x^a + C η(x, x)`; small translation invariance forces
   `σ` constant, and weight-one conformal dilation invariance `σ(x) = r⁻¹ σ(r x)` forces `σ = 0`.
7. Consequently, no finite-order contact-jet frame representation matching the optical Chern
   classes on `Q` can intertwine its contact-symmetry-invariant sections injectively into
   small-translation- and weight-one-dilation-invariant flat optical sections.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- Proposition 9.3 (manuscript L1847–1877): contact-local optical bundle obstruction on the
flat ray germ. -/
def T_9_3_contact_local_optical_obstruction_v1 : Prop :=
  -- (1) Every Lie algebra hom sp_4(ℂ) → gl_2(ℂ) is zero, and every holomorphic Sp_4(ℂ) → GL_2(ℂ)
  --     representation is identically 1 (connectedness via symplectic transvection generation)
  ((∀ rho : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      IsP93Sp4LieHom rho → ∀ X, IsP93Sp4Lie X → rho X = 0) ∧
   (∀ (PiSp rhoSp : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsP93Sp4LieHom rhoSp → IsP93HoloSp4Rep PiSp rhoSp →
      ∀ g, IsP93Sp4Group g → PiSp g = 1)) ∧
  -- (2) Sp_4(ℂ) acts transitively on H \ {0}
  (∀ u v : Fin 4 → ℂ, u ≠ 0 → v ≠ 0 →
    ∃ g : Matrix (Fin 4) (Fin 4) ℂ, IsP93Sp4Group g ∧ g.mulVec u = v) ∧
  -- (3) Exact contact isotropy bracket identity (`eq:gg-contact-isotropy-bracket`)
  ((∀ l m : P93Poly, IsP93HorizModule 0 1 l → IsP93HorizModule 0 1 m →
      p93PoissonH l m = MvPolynomial.C ((p93PoissonH l m).coeff 0) ∧
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        p93ContactBracket (MvPolynomial.X 0 ^ a * l) (MvPolynomial.X 0 ^ b * m) =
          MvPolynomial.C ((p93PoissonH l m).coeff 0) * MvPolynomial.X 0 ^ (a + b) +
            (((b : ℂ) - (a : ℂ)) / 2) • (MvPolynomial.X 0 ^ (a + b - 1) * l * m)) ∧
   (p93PoissonH (MvPolynomial.X 1) (MvPolynomial.X 3)).coeff 0 = 1) ∧
  -- (4) Finite-order contact-jet Lie algebra and group representations factor through ℂ^* dilation
  ((∀ (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ),
      2 ≤ N → IsP93ContactJetLieHom N rho →
        (∀ X, IsP93Sp4Lie X → rho (p93Sp4ToQuad X) = 0) ∧
        (∀ (a d : ℕ), 0 < d → 2 ≤ 2 * a + d → 2 * a + d ≤ N →
          ∀ f, IsP93HorizModule a d f → rho f = 0) ∧
        (∀ k : ℕ, 2 ≤ k → 2 * k ≤ N → rho (MvPolynomial.X 0 ^ k) = 0) ∧
        (∀ f, IsP93IsoJet N f →
          rho f = f.coeff (Finsupp.single 0 1) • rho (MvPolynomial.X 0))) ∧
   (∀ (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
      (Pi : ℂ → Matrix (Fin 4) (Fin 4) ℂ → List P93Poly → Matrix (Fin 2) (Fin 2) ℂ),
      2 ≤ N → IsP93ContactJetGroupRep N rho Pi →
        (∀ g, IsP93Sp4Group g → Pi 1 g [] = 1) ∧
        (∀ L, (∀ f ∈ L, IsP93UnipJet N f) → Pi 1 1 L = 1) ∧
        ∃ Phi : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
          IsP93HoloCStarRep Phi ∧
          (∀ lam g L, lam ≠ 0 → IsP93Sp4Group g → (∀ f ∈ L, IsP93UnipJet N f) →
            Pi lam g L = Phi lam) ∧
          ∃ a b : ℤ, HasP93CharWeights Phi a b)) ∧
  -- (5) Holomorphic ℂ^* character splitting, Chern-class matching on Q = ℙ^1 × ℙ^1,
  --     and nonzero fiber vector invariant under the entire contact-jet isotropy group & algebra
  ((∀ Phi, IsP93HoloCStarRep Phi → ∃ a b : ℤ, HasP93CharWeights Phi a b) ∧
   (∀ a b : ℤ, p93ChernSum a b = p93OpticalChern ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
   (∀ Phi, IsP93HoloCStarRep Phi →
     (∃ a b : ℤ, HasP93CharWeights Phi a b ∧ p93ChernSum a b = p93OpticalChern) →
     ∃ v0 : Fin 2 → ℂ, v0 ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → (Phi z).mulVec v0 = v0) ∧
   (∀ (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
      (Pi : ℂ → Matrix (Fin 4) (Fin 4) ℂ → List P93Poly → Matrix (Fin 2) (Fin 2) ℂ),
      2 ≤ N → IsP93ContactJetGroupRep N rho Pi →
      (∀ a b : ℤ, HasP93CharWeights (fun lam => Pi lam 1 []) a b →
        p93ChernSum a b = p93OpticalChern) →
      ∃ v0 : Fin 2 → ℂ, v0 ≠ 0 ∧ IsP93ContactJetInvariantVec N rho Pi v0)) ∧
  -- (6) Whole-neighborhood flat optical sections Hess_0 σ = 0, translations, weight-1 dilations
  ((∀ (R : ℝ) (sigma : P93SpacePt → ℂ), 0 < R →
      IsP93FlatOpticalSection (Metric.ball (0 : P93SpacePt) R) sigma →
      ∃ (A : ℂ) (B : FixedTangent.Index → ℂ) (C : ℂ),
        ∀ x ∈ Metric.ball (0 : P93SpacePt) R, sigma x = p93OpticalModel A B C x) ∧
   (∀ (A : ℂ) (B : FixedTangent.Index → ℂ) (C : ℂ) (R : ℝ),
      IsP93FlatOpticalSection (Metric.ball (0 : P93SpacePt) R) (p93OpticalModel A B C)) ∧
   (∀ (R : ℝ) (sigma : P93SpacePt → ℂ), 0 < R →
      IsP93FlatOpticalSection (Metric.ball (0 : P93SpacePt) R) sigma →
      IsP93SmallTransInvariant R sigma →
      (∀ x ∈ Metric.ball (0 : P93SpacePt) R, sigma x = sigma 0) ∧
      (IsP93WeightOneDilationInvariant R sigma →
        ∀ x ∈ Metric.ball (0 : P93SpacePt) R, sigma x = 0))) ∧
  -- (7) Combined Proposition 9.3 non-existence obstruction
  (¬ ∃ (N : ℕ) (R : ℝ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
      (Pi : ℂ → Matrix (Fin 4) (Fin 4) ℂ → List P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
      (ident : (Fin 2 → ℂ) → (P93SpacePt → ℂ)),
      2 ≤ N ∧ 0 < R ∧ IsP93ContactJetGroupRep N rho Pi ∧
      (∀ a b : ℤ, HasP93CharWeights (fun lam => Pi lam 1 []) a b →
        p93ChernSum a b = p93OpticalChern) ∧
      (∀ v : Fin 2 → ℂ, IsP93ContactJetInvariantVec N rho Pi v →
        IsP93FlatOpticalSection (Metric.ball (0 : P93SpacePt) R) (ident v) ∧
        IsP93SmallTransInvariant R (ident v) ∧
        IsP93WeightOneDilationInvariant R (ident v)) ∧
      (∀ v : Fin 2 → ℂ, v ≠ 0 → IsP93ContactJetInvariantVec N rho Pi v →
        ∃ x ∈ Metric.ball (0 : P93SpacePt) R, ident v x ≠ 0))

end ProjectiveTwistorEinsteinGerms.Cards
