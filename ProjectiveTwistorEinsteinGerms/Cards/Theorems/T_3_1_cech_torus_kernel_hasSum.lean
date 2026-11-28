module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Expansion of a product kernel inside the coefficient functional. Let `0 < r`, `0 < t`,
`‖x‖ < r`, `F` continuous on the torus `|w⁰| = |w¹| = r`, `|z| = t`. Let `E j` be continuous
on `|z| = t` with `∑ j, E j z = K z` there and `‖E j z‖ ≤ v j` with `v` summable, and assume
`z^(-h₀-1) E j z = a j z^(-e j - 1)` for all `z`. Then over `(k₀, k₁, j) ∈ ℕ³`,
`∑ cechCoeff r t (k₀+k₁) k₁ (e j) F · (x⁰)^k₀ (x¹)^k₁ a j` equals the `(0, 0, h₀)`
coefficient on the torus `(r, r, t)` of `(1 - x⁰/w⁰)⁻¹ (1 - x¹/w¹)⁻¹ K(z) F(w, z)`. -/
def T_3_1_cech_torus_kernel_hasSum : Prop :=
  ∀ (F : CechPt → ℂ) (r t : ℝ) (h₀ : ℤ) (x : CechFiber) (a : ℕ → ℂ) (E : ℕ → ℂ → ℂ)
    (K : ℂ → ℂ) (v : ℕ → ℝ) (e : ℕ → ℤ),
    0 < r → 0 < t → ‖x‖ < r →
    ContinuousOn F {q : CechPt | ‖q.1 0‖ = r ∧ ‖q.1 1‖ = r ∧ ‖q.2‖ = t} →
    Summable v →
    (∀ (j : ℕ) (z : ℂ), ‖z‖ = t → ‖E j z‖ ≤ v j) →
    (∀ z : ℂ, ‖z‖ = t → HasSum (fun j => E j z) (K z)) →
    (∀ j, ContinuousOn (E j) (Metric.sphere 0 t)) →
    (∀ (j : ℕ) (z : ℂ), z ^ (-h₀ - 1) * E j z = a j * z ^ (-(e j) - 1)) →
    HasSum (fun i : ℕ × ℕ × ℕ =>
        cechCoeff r t (i.1 + i.2.1) i.2.1 (e i.2.2) F * (x 0 ^ i.1 * x 1 ^ i.2.1 * a i.2.2))
      (cechCoeff r t 0 0 h₀ (fun q : CechPt =>
        (1 - x 0 / q.1 0)⁻¹ * ((1 - x 1 / q.1 1)⁻¹ * (K q.2 * F q))))

end ProjectiveTwistorEinsteinGerms.Cards
