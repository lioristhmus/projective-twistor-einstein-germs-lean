module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The ordered derivatives of a flat contour field at `x = 0` are Laurent coefficients:
if `F` is holomorphic on the overlap of the standard neighborhood `(δ, ρ)` and `0 < s < δ`,
then for every order `r` and slot values `u`, `p`,
`∂_{A₁A'₁} ⋯ ∂_{A_rA'_r} C⁺_{A_{r+1}…A_{r+4}}(0) = (r+4-a)! a! · [(w⁰)^{r+4-a} (w¹)^a ζ^{-j-1}] F`,
where `a` is the number of unprimed slots `u` equal to one, `j` the number of primed slots
`p` equal to one, and `[…] F` the coefficient extracted on the torus of radii `(s, s, 1)`.
For `C⁻` the roles are exchanged: `a` counts the unprimed slots `p` (`r` of them), `j` the
primed slots `u` (`r + 4` of them), and the fiber degree is `r`. -/
def T_3_1_residue_flat_array_coeff : Prop :=
  ∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F → ∀ s : ℝ, 0 < s → s < δ →
    (∀ (r : ℕ) (u : HighestSpinor.Slots r → Fin 2) (p : Fin r → Fin 2),
      residueFlatArrayPlus (residueFlatContourPlus F) r u p =
        (((Nat.factorial (r + 4 - (HighestSpinor.count u : ℕ)) *
            Nat.factorial (HighestSpinor.count u : ℕ) : ℕ)) : ℂ) *
          cechCoeff s 1 (r + 4) (HighestSpinor.count u : ℕ)
            (-((Spinor.onesCount p : ℕ) : ℤ) - 1) F) ∧
    (∀ (r : ℕ) (u : HighestSpinor.Slots r → Fin 2) (p : Fin r → Fin 2),
      residueFlatArrayMinus (residueFlatContourMinus F) r u p =
        (((Nat.factorial (r - (Spinor.onesCount p : ℕ)) *
            Nat.factorial (Spinor.onesCount p : ℕ) : ℕ)) : ℂ) *
          cechCoeff s 1 r (Spinor.onesCount p : ℕ)
            (-((HighestSpinor.count u : ℕ) : ℤ) - 1) F)

end ProjectiveTwistorEinsteinGerms.Cards
