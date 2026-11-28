module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

/-!
# §5 (manuscript 671–692): the derived dual class `G(η, ϱ)`

The negative input of Theorem 3.1 has normal coefficients `c⁻_{r,a,j}` (weight `-6`,
fiber degree `r`, `a ≤ r`, `j ≤ r + 4`). The derived dual class is
`G(η, ϱ) = Σ_{r,a,j} (-1)^r (r-a)! a! / ((r+4-j)! j!) c⁻_{r,a,j} (η⁰)^{r+4-j} (η¹)^j ϱ^{-a-1}`.
It is read as a weight-`2` normal series on the dual chart, with the same point type
`CechPt`: `p.1 0 = η⁰`, `p.1 1 = η¹`, `p.2 = ϱ`. Its array has fiber degree `n = r + 4`,
fiber index `j` (the power of `η¹`) and Laurent index `a` (the power `ϱ^{-a-1}`).
The inverse array recovers `c⁻` by the reciprocal multiplier.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient multiplier `(-1)^r (r-a)! a! / ((r+4-j)! j!)`. -/
def derivedDualMultiplier (r a j : ℕ) : ℂ :=
  (-1) ^ r * ((Nat.factorial (r - a) * Nat.factorial a : ℕ) : ℂ) /
    ((Nat.factorial (r + 4 - j) * Nat.factorial j : ℕ) : ℂ)

/-- The weight-`2` array of `G`: at `(n, j, a)` with `n = r + 4` it is
`(-1)^r (r-a)! a! / ((r+4-j)! j!) · c (r) a j`; zero for `n < 4`. -/
def derivedDualArray (c : ℕ → ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ :=
  fun n j a => if 4 ≤ n then derivedDualMultiplier (n - 4) a j * c (n - 4) a j else 0

/-- The inverse: `c r a j = (-1)^r (r+4-j)! j! / ((r-a)! a!) · d (r+4) j a`. -/
def derivedDualInverseArray (d : ℕ → ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ :=
  fun r a j =>
    (-1) ^ r * ((Nat.factorial (r + 4 - j) * Nat.factorial j : ℕ) : ℂ) /
      ((Nat.factorial (r - a) * Nat.factorial a : ℕ) : ℂ) * d (r + 4) j a

/-- The derived dual class `G(η, ϱ)` as the weight-`2` normal series of `derivedDualArray c`,
evaluated at `p = (η, ϱ)`. -/
def derivedDualClass (c : ℕ → ℕ → ℕ → ℂ) : CechPt → ℂ :=
  cechNormalSeries 2 (derivedDualArray c)

end ProjectiveTwistorEinsteinGerms.Cards
