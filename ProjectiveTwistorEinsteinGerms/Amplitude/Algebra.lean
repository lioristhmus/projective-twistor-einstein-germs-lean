module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The actual finite amplitude algebra

The coefficient algebra in public paper v1.0, Section 6.3, is
`ℂ[ε] / (ε^(N+1))`. Its polynomial representative is a monic remainder.
Evaluation of that representative at one is an ordinary function; it is not
a ring homomorphism sending the nilpotent amplitude parameter to one.

This module defines that algebra. It does not define the corrected geometric
stage, its prescribed normalizer, or the analytic Cartan comparison tuple.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Amplitude

/-- The polynomial defining the paper's order-`N` amplitude quotient. -/
def vanishingPolynomial (N : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ (N + 1)

/-- The actual complex algebra `A_N = ℂ[ε] / (ε^(N+1))`. -/
abbrev JetAlgebra (N : ℕ) := AdjoinRoot (vanishingPolynomial N)

/-- The class of the amplitude variable in `A_N`. -/
def parameter (N : ℕ) : JetAlgebra N :=
  AdjoinRoot.root (vanishingPolynomial N)

theorem vanishingPolynomial_monic (N : ℕ) : (vanishingPolynomial N).Monic := by
  exact Polynomial.monic_X.pow _

theorem parameter_pow_succ (N : ℕ) : parameter N ^ (N + 1) = 0 := by
  change (AdjoinRoot.mk (vanishingPolynomial N) Polynomial.X) ^ (N + 1) = 0
  rw [← map_pow]
  exact AdjoinRoot.mk_self

/-- The unique coefficient polynomial of degree at most `N`, chosen by monic division. -/
def coefficientPolynomial (N : ℕ) : JetAlgebra N →ₗ[ℂ] Polynomial ℂ :=
  AdjoinRoot.modByMonicHom (vanishingPolynomial_monic N)

theorem coefficientPolynomial_represents (N : ℕ) (x : JetAlgebra N) :
    AdjoinRoot.mk (vanishingPolynomial N) (coefficientPolynomial N x) = x := by
  exact AdjoinRoot.mk_leftInverse (vanishingPolynomial_monic N) x

theorem coefficientPolynomial_degree_lt (N : ℕ) (x : JetAlgebra N) :
    (coefficientPolynomial N x).degree < (N + 1 : ℕ) := by
  induction x using AdjoinRoot.induction_on
  rename_i p
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]
  simpa [vanishingPolynomial] using
    Polynomial.degree_modByMonic_lt p (vanishingPolynomial_monic N)

/-- The paper's `X_N(1)` operation on a single amplitude-algebra coefficient. -/
def polynomialValueAtOne (N : ℕ) (x : JetAlgebra N) : ℂ :=
  (coefficientPolynomial N x).eval 1

theorem no_ringHom_parameter_one (N : ℕ) :
    ¬ ∃ f : JetAlgebra N →+* ℂ, f (parameter N) = 1 := by
  rintro ⟨f, hf⟩
  have h := congrArg f (parameter_pow_succ N)
  rw [map_pow, map_zero, hf, one_pow] at h
  exact one_ne_zero h

end ProjectiveTwistorEinsteinGerms.Amplitude
