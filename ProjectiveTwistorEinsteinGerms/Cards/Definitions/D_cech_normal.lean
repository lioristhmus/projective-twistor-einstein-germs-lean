module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart

/-!
# Normal Laurent monomials, surviving indices and the normal series

At fiber degree `n` and weight `m` the surviving monomials are
`(w⁰)^(n-a) (w¹)^a ζ^(-j-1)` with `0 ≤ a ≤ n` and `0 ≤ j ≤ n - m - 2`
(Laurent exponents `m - n + 1 ≤ h ≤ -1`). A coefficient array is a function of
`(n, a, j)`; it is supported when it vanishes off the surviving indices.
The normal series is grouped by fiber degree `n`; each group is a finite sum.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(w⁰)^(n-a) (w¹)^a`. -/
def cechFiberMonomial (n a : ℕ) (w : CechFiber) : ℂ := w 0 ^ (n - a) * w 1 ^ a

/-- `(w⁰)^(n-a) (w¹)^a ζ^(-j-1)`. -/
def cechNormalMonomial (n a j : ℕ) (p : CechPt) : ℂ :=
  cechFiberMonomial n a p.1 * p.2 ^ (-(j : ℤ) - 1)

/-- The surviving index set of weight `m`: `a ≤ n` and `j ≤ n - m - 2`. -/
def CechSurvivingIndex (m : ℤ) (n a j : ℕ) : Prop :=
  a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2

/-- The number of surviving values of `j` at fiber degree `n` (zero when `n ≤ m + 1`). -/
def cechJCount (m : ℤ) (n : ℕ) : ℕ := ((n : ℤ) - m - 1).toNat

/-- The fiber-degree-`n` part of the normal series. -/
def cechNormalTerm (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (n : ℕ) (p : CechPt) : ℂ :=
  ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount m n),
    c n a j * cechNormalMonomial n a j p

/-- The normal series `∑_n ∑_a ∑_j c n a j (w⁰)^(n-a) (w¹)^a ζ^(-j-1)`. -/
def cechNormalSeries (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (p : CechPt) : ℂ :=
  ∑' n : ℕ, cechNormalTerm m c n p

/-- The array vanishes off the surviving indices of weight `m`. -/
def CechSupported (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ n a j : ℕ, ¬ CechSurvivingIndex m n a j → c n a j = 0

/-- Exponential bound `‖c n a j‖ ≤ A * B ^ n`. -/
def CechExpBounded (c : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ n a j : ℕ, ‖c n a j‖ ≤ A * B ^ n

/-- A complete surviving coefficient array of weight `m` with exponential growth. -/
def CechNormalArray (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) : Prop :=
  CechSupported m c ∧ CechExpBounded c

end ProjectiveTwistorEinsteinGerms.Cards
