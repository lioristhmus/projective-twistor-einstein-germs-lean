module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Proposition 5.9 Block I-D Card D2: Filtration Preservation of `P.repair` and `P.liftCorrection`

Pure statement card (zero `T_*` / `C_*` imports).
Formalizes the degree/filtration-preservation assertions of Proposition 5.9 (manuscript L1168) for
any `IsP59RepairPresentation P`:
1. **`P.liftCorrection` filtration (exact skeleton L61–63)**: for every `m ≥ 2`, `h : D5C m`,
   charts `i, j`, and open set `U ⊆ ℂ^5` on which `P.liftCorrection m h i j` is analytic,
   `P.liftCorrection m h i j ∈ k5Ideal U (m + 1)`.
2. **`P.repair` tube-cocycle filtration**: for every nested angular/normal radii
   `1 < r < s < R₀`, `0 < δ`, there exists a uniform shrunk tube radius `0 < δ'' ≤ δ` (depending
   only on `r, s, R₀, δ`) such that for any two bounded holomorphic K5 2-cocycles `r₁, r₂` on
   `ft13TripleTube δ R₀` whose difference lies in `k5Ideal (ft13TripleTube δ R₀ i j k) (d + 1)`,
   their repairs satisfy `P.repair r₁ i j - P.repair r₂ i j ∈ k5Ideal (ft13OverlapTube δ'' r j i) (d + 1)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Filtration preservation of `P.liftCorrection` and `P.repair` (Proposition 5.9, L1168) for any
`IsP59RepairPresentation P`. -/
def T_5_9_repair_lift_filtration_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsP59RepairPresentation P →
    (∀ (m : ℕ), 2 ≤ m → ∀ (h : D5C m) (i j : K5Chart) (U : Set P9Pt),
      IsOpen U → AnalyticOnNhd ℂ (P.liftCorrection m h i j) U →
      P.liftCorrection m h i j ∈ k5Ideal U (m + 1)) ∧
    ∀ {r s R₀ δ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ →
      ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
        ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
        ∀ (d : ℕ) (r₁ r₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
          (∀ i j k, DifferentiableOn ℂ (r₁ i j k) (ft13TripleTube δ R₀ i j k)) →
          (∀ i j k, DifferentiableOn ℂ (r₂ i j k) (ft13TripleTube δ R₀ i j k)) →
          (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₁ i j k w‖ ≤ M₁) →
          (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₂ i j k w‖ ≤ M₂) →
          ft13IsK5CocycleOn δ R₀ r₁ → ft13IsK5CocycleOn δ R₀ r₂ →
          (∀ i j k, (fun z => r₁ i j k z - r₂ i j k z) ∈
            k5Ideal (ft13TripleTube δ R₀ i j k) (d + 1)) →
          ∀ i j, (fun z => P.repair r₁ i j z - P.repair r₂ i j z) ∈
            k5Ideal (ft13OverlapTube δ'' r j i) (d + 1)

end ProjectiveTwistorEinsteinGerms.Cards

end
