module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

/-!
# Theorem E.1 (Stage 3): Parallel frame, line-valued radial primitive `u_a`, fixed `ℂ`-linear
# representative inverse `K_Z`, curved Penrose contour `P_Z`, and §E.4 actual bounded coboundary
# (manuscript Appendix E Theorem E.1, §§E.3–E.4, L3564–3584, L3676–3709)

For any marked normal Einstein background `(Λ, g, ρ, E)` equipped with §E.2 short-leaf quotient
data `IsE2ShortLeafData g E R₀ r ε U O φ H Γ` (`R₀ ≤ ρ`, fiber radius `4/3`, overlap annulus
`(3/4, 4/3)`):
1. **Parallel line frame & induced quotient transition**: `t_a^{(1)}` and `t_a = (t_a^{(1)})^6`
   are analytic and nonvanishing on `ball 0 (2 * r) ×ˢ U a`, equal `1` at `λ = 0`, and satisfy
   `∂_{λ^A} t_a + 6 α_a(A) t_a = 0`; `lam_Z` is analytic and nonvanishing on `O false true` and
   satisfies the exact overlap leaf-invariance identity
   `t_N(λ_N, z)⁻¹ * ζ^{-6} * t_S(λ_S, φ_NS z) = lam_Z(z)^6`.
2. **Line-valued radial primitive `u_a` (§E.3 eq. L3683)**: for every negative massless field
   `IsNegMasslessOn g E ρ' ψ` (`R₀ ≤ ρ' ≤ ρ`), `u_a` is analytic on `ball 0 (2 * r) ×ˢ U a`,
   vanishes at `λ = 0`, satisfies `D_{E_A^a}^{-6} (u_a ∘ (free_a, H_a)) = k_a(A)` on
   `{p ∈ ball 0 r ×ˢ ball 0 2 | H a p ∈ U a}`, and obeys the derivative-linear radial bound
   `‖u_a(λ, z)‖ ≤ C * ‖λ‖ * (M₀ + M₁)` on every compact subset of `ball 0 (2 * r) ×ˢ U a`.
3. **Fixed `ℂ`-linear representative inverse `K_Z` (§E.3 L3693)**:
   (a) exact `ℂ`-linearity in `ψ`;
   (b) `K_Z ψ` is analytic on `O false true`, satisfies
       `q_+^*(K_Z ψ) = h_ψ - δ u` on `ball 0 ε ×ˢ {(4/3)⁻¹ < ‖ζ‖ < 4/3}`, and gives the exact
       right-inverse `P_Z(K_Z ψ) = ψ` on `ball 0 ε`;
   (c) uniform derivative-linear norm bound `‖K_Z ψ z‖ ≤ C * (M₀ + M₁)` on every compact
       `K ⊆ O false true`.
4. **Curved Penrose contour `P_Z` (`e1CurvedContour2Chart`)**:
   (a) exact `ℂ`-linearity in `b`;
   (b) for every holomorphic `b` on `O false true`, `IsNegMasslessOn g E ε (P_Z b)`;
   (c) vanishes on `lam_Z^6`-coboundaries `b z = lam_Z z ^ 6 * vS (φ false true z) - vN z`.
5. **§E.4 actual bounded holomorphic coboundary and left-inverse `K_Z(P_Z b) - b = δ_Z v`**:
   there exist a fixed normal radius `0 < δ' < ε` (with fixed quotient boxes
   `V'_a = e1QuotientBox δ' (11 / 10) ⊆ U a`) and a fixed uniform constant `C_cob > 0`
   (independent of `b` and of any Taylor order) such that:
   (a) if `P_Z b = 0` on `ball 0 ε`, then `v a := e1CoboundaryCochain g E H Γ b a` is analytic
       on `V'_a`, satisfies `b z = lam_Z z ^ 6 * v true (φ false true z) - v false z` on
       `{z ∈ V'_N | φ false true z ∈ V'_S}`, and obeys `‖v a z‖ ≤ C_cob * M` whenever
       `‖b (H false (x, ζ))‖ ≤ M` on `closedBall 0 δ' × {(4/3)⁻¹ < ‖ζ‖ < 4/3}`;
   (b) for EVERY holomorphic `b` on `O false true`, there exist a fixed shrunk overlap
       `O_in ⊆ O false true`, `0 < δ'' ≤ δ'`, and uniform constants `C', C_b > 0` (independent
       of `b`) such that `K_Z(P_Z b)` is analytic on `O_in`, `P_Z(K_Z(P_Z b) - b) = 0` on
       `ball 0 δ''`, `K_Z(P_Z b) - b` is the exact `lam_Z^6`-coboundary of
       `v := e1CoboundaryCochain g E H Γ (fun z => K_Z (P_Z b) z - b z)` on `V''_a`,
       `‖v a z‖ ≤ C' * M` whenever `‖(K_Z(P_Z b) - b)(H false (x, ζ))‖ ≤ M` on `closedBall 0 δ''`,
       `‖v a z‖ ≤ C_b * M` whenever `‖b (H false (x, ζ))‖ ≤ M` on `closedBall 0 (ε / 2)`, and
       `OrdinaryClassEquiv` holds between `K_Z(P_Z b)` and `b` on the two-chart atlas.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Stage 3 main theorem: full Theorem E.1 core — parallel frame, radial primitive `u_a`,
fixed `ℂ`-linear inverse `K_Z`, curved contour `P_Z`, two-sided inverses, uniform bounds,
§E.4 actual bounded coboundary, and `OrdinaryClassEquiv` / arbitrary-atlas bridge. -/
def T_e_1_penrose_inverse : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ →
    IsRadialFrameOn g ρ E →
    R₀ ≤ ρ →
    IsE2ShortLeafData g E R₀ r ε U O φ H Γ →
    -- (1) Parallel line frame `t_a^{(1)}, t_a` and induced quotient transition `lam_Z`
    ((∀ a : Bool,
        AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor1 g E Γ a q.1 q.2)
          (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
        AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 g E Γ a q.1 q.2)
          (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
        (∀ z ∈ U a, e1ParallelFactor1 g E Γ a 0 z = 1 ∧ e1ParallelFactor6 g E Γ a 0 z = 1) ∧
        (∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U a,
          e1ParallelFactor1 g E Γ a lam z ≠ 0 ∧ e1ParallelFactor6 g E Γ a lam z ≠ 0 ∧
          ∀ A : SpinIndex,
            fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu z) lam (Pi.single A 1) +
              6 * e1AlphaRelConn g E a A (Γ a lam z) * e1ParallelFactor6 g E Γ a lam z = 0)) ∧
      AnalyticOnNhd ℂ (e1QuotientLineTrans g E φ Γ) (O false true) ∧
      (∀ z ∈ O false true, e1QuotientLineTrans g E φ Γ z ≠ 0) ∧
      (∀ x ∈ ball (0 : Point) ε, ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
        (e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)))⁻¹ *
          ζ ^ (-6 : ℤ) *
          e1ParallelFactor6 g E Γ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) =
        e1QuotientLineTrans g E φ Γ (H false (x, ζ)) ^ 6)) ∧
    -- (2) Explicit line-valued radial primitive `u_a` (§E.3)
    ((∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
        ∀ a : Bool,
          AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1RadialPrimitive g E Γ ψ a q.1 q.2)
            (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
          (∀ z ∈ U a, e1RadialPrimitive g E Γ ψ a 0 z = 0) ∧
          (∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2, H a p ∈ U a → ∀ A : SpinIndex,
            e1RelDerivE g E a A (-6)
              (fun q => e1RadialPrimitive g E Γ ψ a (e1AlphaFree a q.1) (H a q)) p =
              e1SplitNorm g E ψ a A p)) ∧
      (∀ (a : Bool) (K : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ))),
        IsCompact K → K ⊆ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a →
        ∃ (r₁ C : ℝ), 0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
          ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ),
            R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
            0 ≤ M₀ → 0 ≤ M₁ →
            (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
              ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
            ∀ q ∈ K, ‖e1RadialPrimitive g E Γ ψ a q.1 q.2‖ ≤ C * ‖q.1‖ * (M₀ + M₁))) ∧
    -- (3) Fixed `ℂ`-linear representative inverse `K_Z` (§E.3): linearity, holomorphy, right-inverse, bound
    ((∀ (ρ' : ℝ) (c₁ c₂ : ℂ) (ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ₁ → IsNegMasslessOn g E ρ' ψ₂ →
        ∀ z ∈ O false true,
          e1PenroseInverse g E φ Γ (fun x B => c₁ * ψ₁ x B + c₂ * ψ₂ x B) z =
            c₁ * e1PenroseInverse g E φ Γ ψ₁ z + c₂ * e1PenroseInverse g E φ Γ ψ₂ z) ∧
      (∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
        AnalyticOnNhd ℂ (e1PenroseInverse g E φ Γ ψ) (O false true) ∧
        (∀ x ∈ ball (0 : Point) ε, ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
          e1QuotientPullback g E H Γ (e1PenroseInverse g E φ Γ ψ) (x, ζ) =
            e1FiveTermLift ψ (x, ζ) -
              (ζ ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) -
                e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, ζ)))) ∧
        (∀ x ∈ ball (0 : Point) ε, ∀ B,
          e1CurvedContour2Chart g E H Γ (e1PenroseInverse g E φ Γ ψ) x B = ψ x B)) ∧
      (∀ K : Set (Fin 3 → ℂ), IsCompact K → K ⊆ O false true →
        ∃ (r₁ C : ℝ), 0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
          ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ),
            R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
            0 ≤ M₀ → 0 ≤ M₁ →
            (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
              ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
            ∀ z ∈ K, ‖e1PenroseInverse g E φ Γ ψ z‖ ≤ C * (M₀ + M₁))) ∧
    -- (4) Curved Penrose contour `P_Z`: linearity, massless equation, coboundary vanishing
    ((∀ (c₁ c₂ : ℂ) (b₁ b₂ : (Fin 3 → ℂ) → ℂ),
        DifferentiableOn ℂ b₁ (O false true) → DifferentiableOn ℂ b₂ (O false true) →
        ∀ x ∈ ball (0 : Point) ε, ∀ B,
          e1CurvedContour2Chart g E H Γ (fun z => c₁ * b₁ z + c₂ * b₂ z) x B =
            c₁ * e1CurvedContour2Chart g E H Γ b₁ x B +
              c₂ * e1CurvedContour2Chart g E H Γ b₂ x B) ∧
      (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O false true) →
        IsNegMasslessOn g E ε (e1CurvedContour2Chart g E H Γ b)) ∧
      (∀ (vN vS : (Fin 3 → ℂ) → ℂ),
        DifferentiableOn ℂ vN (U false) → DifferentiableOn ℂ vS (U true) →
        ∀ x ∈ ball (0 : Point) ε, ∀ B,
          e1CurvedContour2Chart g E H Γ
            (fun z => e1QuotientLineTrans g E φ Γ z ^ 6 * vS (φ false true z) - vN z) x B = 0)) ∧
    -- (5) §E.4 actual bounded holomorphic coboundary, left-inverse with uniform bounds, and `OrdinaryClassEquiv`
    (∃ (δ' C_cob : ℝ), 0 < δ' ∧ δ' < ε ∧ 0 < C_cob ∧
      (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U a) ∧
      (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O false true) →
        (∀ x ∈ ball (0 : Point) ε, ∀ B, e1CurvedContour2Chart g E H Γ b x B = 0) →
        (∀ a : Bool, AnalyticOnNhd ℂ (e1CoboundaryCochain g E H Γ b a)
          (e1QuotientBox δ' (11 / 10 : ℝ))) ∧
        (∀ z ∈ O false true, z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
          φ false true z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
          b z = e1QuotientLineTrans g E φ Γ z ^ 6 *
              e1CoboundaryCochain g E H Γ b true (φ false true z) -
            e1CoboundaryCochain g E H Γ b false z) ∧
        (∀ M : ℝ, 0 ≤ M →
          (∀ x ∈ closedBall (0 : Point) δ', ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
            ‖b (H false (x, ζ))‖ ≤ M) →
          ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
            ‖e1CoboundaryCochain g E H Γ b a z‖ ≤ C_cob * M)) ∧
      (∃ (O_in : Set (Fin 3 → ℂ)) (δ'' C' C_b : ℝ),
        IsOpen O_in ∧ O_in ⊆ O false true ∧ 0 < δ'' ∧ δ'' ≤ δ' ∧ 0 < C' ∧ 0 < C_b ∧
        (∀ z ∈ O false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
          φ false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_in) ∧
        ∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O false true) →
          let KPb := e1PenroseInverse g E φ Γ (e1CurvedContour2Chart g E H Γ b)
          let d := fun z => KPb z - b z
          AnalyticOnNhd ℂ KPb O_in ∧
          (∀ x ∈ ball (0 : Point) δ'', ∀ B, e1CurvedContour2Chart g E H Γ d x B = 0) ∧
          (∀ a : Bool, AnalyticOnNhd ℂ (e1CoboundaryCochain g E H Γ d a)
            (e1QuotientBox δ'' (11 / 10 : ℝ))) ∧
          (∀ z ∈ O false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
            φ false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
            KPb z - b z = e1QuotientLineTrans g E φ Γ z ^ 6 *
                e1CoboundaryCochain g E H Γ d true (φ false true z) -
              e1CoboundaryCochain g E H Γ d false z) ∧
          (∀ M : ℝ, 0 ≤ M →
            (∀ x ∈ closedBall (0 : Point) δ'', ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
              ‖d (H false (x, ζ))‖ ≤ M) →
            ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
              ‖e1CoboundaryCochain g E H Γ d a z‖ ≤ C' * M) ∧
          (∀ M : ℝ, 0 ≤ M →
            (∀ x ∈ closedBall (0 : Point) (ε / 2), ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
              ‖b (H false (x, ζ))‖ ≤ M) →
            ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
              ‖e1CoboundaryCochain g E H Γ d a z‖ ≤ C_b * M) ∧
          OrdinaryClassEquiv U O φ (e1QuotientSkyLine H) (e1TwoChartBundleTrans g E φ Γ)
            (e1TwoChartCocycle g E φ Γ KPb) (e1TwoChartCocycle g E φ Γ b)))

end ProjectiveTwistorEinsteinGerms.Cards
