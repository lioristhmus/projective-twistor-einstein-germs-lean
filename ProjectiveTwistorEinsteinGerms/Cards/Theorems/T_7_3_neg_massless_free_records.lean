module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_curved_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration

/-!
# Curved Negative Massless Free Records, Uniqueness, Nonlinear Einstein Bianchi, and Linearization (`§7.2`)

Statement card (zero `T_*`, `C_*`, or `S_*` imports) for the curved spin-2 massless field
foundation of Proposition 7.3 and Theorem 7.4 (Paper v1.1 §7.2 L1408–1455):

1. **Nonlinear Einstein Bianchi & curved Weyl free-record identity**: for any marked normal
   Einstein metric `(Λ, g, ρ)` (including `Λ = 0`) with radial orthonormal frame `E`, the negative
   Weyl spinor `Ψ⁻(g, E)` satisfies the curved negative massless spin-2 equation `IsNegMasslessOn g E ρ`,
   its free-record readout `negMasslessFreeRecord (Ψ⁻)` equals `germMinusRecord Λ g` at every order
   `r : ℕ`, and `germMinusRecord Λ g = 0` implies `Ψ⁻(g, E) = 0` identically on `ball 0 ρ`.
2. **Factorial Cauchy & Čech encoder convergence**: for any analytic 4-spinor field `ψ` on
   `ball 0 ρ'` (`0 < ρ'`), `negMasslessFreeRecord ψ` obeys the Theorem 3.1 factorial bound
   `ResidueFactorialMinus` and its weight-`-6` residue encoder converges on some standard
   neighborhood `(δ, ρ_c)`.
3. **Curved massless uniqueness**: any curved negative massless field `ψ` on `ball 0 ρ'` (`ρ' ≤ ρ`)
   whose free record `negMasslessFreeRecord ψ` vanishes at all orders `r : ℕ` vanishes identically
   on `ball 0 ρ'`.
4. **1-Parameter linearization**: for any jointly analytic 1-parameter family `(g_t, E_t)` of
   marked normal Einstein metrics and radial frames on `ball 0 R_t ×ˢ ball 0 ρ` with `Ψ⁻(g_0, E_0) = 0`,
   the linearized negative Weyl spinor `linearizedNegWeyl Λ g E` satisfies `IsNegMasslessOn (g 0) (E 0) ρ`
   and its free-record components equal the `t = 0` derivatives of the components of
   `germMinusRecord Λ (g t)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Matrix

/-- Curved massless free-record readout, factorial Čech convergence, uniqueness, nonlinear
Einstein Bianchi identity, and 1-parameter linearization for Proposition 7.3 & Theorem 7.4. -/
def T_7_3_neg_massless_free_records : Prop :=
  -- (1) Nonlinear Einstein Bianchi, curved Weyl free-record identity, and self-dual vanishing
  (∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    IsNegMasslessOn g E ρ (fun x B => negativeWeylSpinor Λ g E x (B 0) (B 1) (B 2) (B 3)) ∧
    (∀ r : ℕ,
      negMasslessFreeRecord (fun x B => negativeWeylSpinor Λ g E x (B 0) (B 1) (B 2) (B 3)) r =
        germMinusRecord Λ g r) ∧
    ((∀ r : ℕ, germMinusRecord Λ g r = 0) →
      ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor Λ g E x A B C D = 0)) ∧
  -- (2) Factorial Cauchy bound and weight-`-6` Čech encoder convergence
  (∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
    0 < ρ' →
    (∀ B : Fin 4 → SpinIndex, AnalyticOnNhd ℂ (fun x => ψ x B) (ball (0 : Point) ρ')) →
    ResidueFactorialMinus (negMasslessFreeRecord ψ) ∧
    ∃ δ ρc : ℝ, IsCechRep δ ρc (residueEncoderMinus (negMasslessFreeRecord ψ))) ∧
  -- (3) Curved massless uniqueness from vanishing free records
  (∀ (Λ : ℂ) (g : MetricField) (ρ ρ' : ℝ) (E : Point → Matrix Index Index ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    0 < ρ' → ρ' ≤ ρ →
    IsNegMasslessOn g E ρ' ψ →
    (∀ r : ℕ, negMasslessFreeRecord ψ r = 0) →
    ∀ x ∈ ball (0 : Point) ρ', ∀ B : Fin 4 → SpinIndex, ψ x B = 0) ∧
  -- (4) 1-Parameter linearization of `Ψ⁻(g_t, E_t)` at a self-dual background `t = 0`
  (∀ (Λ : ℂ) (R_t ρ : ℝ) (g : ℂ → MetricField) (E : ℂ → Point → Matrix Index Index ℂ),
    0 < R_t → 0 < ρ →
    (∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point => g q.1 q.2 i j)
      (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ)) →
    (∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point => E q.1 q.2 i j)
      (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ)) →
    (∀ t ∈ ball (0 : ℂ) R_t, IsMarkedNormalEinsteinOn Λ (g t) ρ ∧ IsRadialFrameOn (g t) ρ (E t)) →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ (g 0) (E 0) x A B C D = 0) →
    IsNegMasslessOn (g 0) (E 0) ρ (linearizedNegWeyl Λ g E) ∧
    ∀ (r : ℕ) (a : Fin (r + 1)) (j : Fin ((r + 4) + 1)),
      Spinor.mixedComponent ℂ r (r + 4) a j (negMasslessFreeRecord (linearizedNegWeyl Λ g E) r) =
        deriv (fun t : ℂ => Spinor.mixedComponent ℂ r (r + 4) a j (germMinusRecord Λ (g t) r)) 0)

end ProjectiveTwistorEinsteinGerms.Cards
