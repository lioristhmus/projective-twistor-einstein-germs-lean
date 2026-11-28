module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Regrouping a Laurent-Taylor family (weight `m`), pure series algebra. At a point
`p = (w, ζ)` with `ζ ≠ 0`, suppose the family `b(k₀, k₁, h) (w⁰)^k₀ (w¹)^k₁ ζ^h` over
`ℕ × ℕ × ℤ` sums to `G`; its `h ≥ 0` part, indexed by `(k₀, k₁, h) ∈ ℕ³`, sums to `A_N`;
and the south family at `(v, ξ) = (w/ζ, 1/ζ)`, with coefficient `b(k₀, k₁, m - n - K)`
when `m - n - K < 0` (else `0`) on `(v⁰)^k₀ (v¹)^k₁ ξ^K` (`n = k₀ + k₁`), sums to `A_S`.
Then the normal series of the array `c(n, a, j) = b(n - a, a, -j - 1)` on the surviving
indices (else `0`) sums to `G - ζ^m A_S - A_N`. -/
def T_3_1_cech_laurent_regroup : Prop :=
  ∀ (m : ℤ) (b : ℕ → ℕ → ℤ → ℂ) (p : CechPt) (G AN AS : ℂ), p.2 ≠ 0 →
    HasSum (fun i : ℕ × ℕ × ℤ =>
        b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)) G →
    HasSum (fun i : ℕ × ℕ × ℕ =>
        b i.1 i.2.1 (i.2.2 : ℤ) * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)) AN →
    HasSum (fun i : ℕ × ℕ × ℕ =>
        (if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
            b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0) *
          ((cechSouthCoord p).1 0 ^ i.1 * (cechSouthCoord p).1 1 ^ i.2.1 *
            (cechSouthCoord p).2 ^ i.2.2)) AS →
    HasSum (fun n : ℕ => cechNormalTerm m
        (fun n a j => if a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2 then
          b (n - a) a (-(j : ℤ) - 1) else 0) n p)
      (G - p.2 ^ m * AS - AN)

end ProjectiveTwistorEinsteinGerms.Cards
