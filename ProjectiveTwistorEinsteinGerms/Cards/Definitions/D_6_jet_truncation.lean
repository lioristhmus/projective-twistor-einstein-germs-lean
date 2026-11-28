module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import Mathlib.Analysis.Analytic.Basic

/-!
# Amplitude jet truncation `j_ε^N` (Theorem 6.3, manuscript 1290; §6.2, 1245; 727)

For `f : ℂ → ℂ` of the amplitude `ε`, `jetTrunc N f ∈ A_N = ℂ[ε]/(ε^{N+1})` is the class of the
degree-`N` Taylor polynomial `Σ_{n ≤ N} a_n ε^n` of `f` at `ε = 0`. Vector-valued families are
truncated componentwise. `jetLift N a` is the polynomial family `ε ↦ q_a(ε)` given by the
coefficient polynomial `q_a` of `a`; `jetApply N F a` is the finite functional calculus
`F(a) = Σ_{k ≤ N} F^{(k)}(a₀)(a − a₀)^k / k!`, `a₀` the residue of `a`; `JetCongruent N f g`
says that `f − g = ε^{N+1} h` near `0` with `h` analytic at `0`. `jetLift`, `jetApply` and
`JetCongruent` are design tools for the polynomial-lift reading (N2) of §6.2; the manuscript has
no corresponding definitions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The degree-`N` Taylor polynomial `Σ_{n ≤ N} a_n X^n` of `f` at `0`. -/
def jetTruncPoly (N : ℕ) (f : ℂ → ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (N + 1), Polynomial.C (ampTaylorCoeff f n) * Polynomial.X ^ n

/-- The amplitude jet truncation `j_ε^N f ∈ A_N`. -/
def jetTrunc (N : ℕ) (f : ℂ → ℂ) : JetAlgebra N :=
  AdjoinRoot.mk (vanishingPolynomial N) (jetTruncPoly N f)

/-- Componentwise jet truncation of a vector-valued family. -/
def jetTruncVec {ι : Type} (N : ℕ) (Y : ℂ → ι → ℂ) : ι → JetAlgebra N :=
  fun i => jetTrunc N (fun ε => Y ε i)

/-- The polynomial amplitude family `ε ↦ q_a(ε)` of a finite coefficient `a ∈ A_N`. -/
def jetLift (N : ℕ) (a : JetAlgebra N) : ℂ → ℂ :=
  fun ε => (coefficientPolynomial N a).eval ε

/-- The finite functional calculus `F(a) = Σ_{k ≤ N} (k!)⁻¹ F^{(k)}(a₀) (a − a₀)^k` on `A_N`,
where `a₀` is the residue (value at `ε = 0`) of `a`. -/
def jetApply (N : ℕ) (F : ℂ → ℂ) (a : JetAlgebra N) : JetAlgebra N :=
  ∑ k ∈ Finset.range (N + 1),
    algebraMap ℂ (JetAlgebra N) (((k.factorial : ℂ))⁻¹ * iteratedDeriv k F (residue N a)) *
      (a - algebraMap ℂ (JetAlgebra N) (residue N a)) ^ k

/-- `f ≡ g mod ε^{N+1}`: near `0`, `f − g = ε^{N+1} • h` with `h` analytic at `0`. -/
def JetCongruent {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ)
    (f g : ℂ → E) : Prop :=
  ∃ h : ℂ → E, AnalyticAt ℂ h 0 ∧ ∀ᶠ ε in nhds (0 : ℂ), f ε - g ε = ε ^ (N + 1) • h ε

end ProjectiveTwistorEinsteinGerms.Cards
