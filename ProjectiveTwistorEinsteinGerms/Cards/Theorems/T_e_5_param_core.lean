module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

/-!
# Theorem E.1 (Stage 4b): §E.5 Holomorphic Parameter Families Core, Generalized Uniform Coboundary
# Core, and `JetCongruent N` Taylor Reduction Compatibility

Helper theorem card supporting `T_e_5_filtration_families` (`Stage 4c`). Bundles:
1. For any `IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ` (with parameter-dependent
   fiber domains `U p`, `O p` containing fixed `p`-independent inner open domains `U_in`, `O_in`):
   - (1a) Joint holomorphy of parallel frames `t_a^{(1)}`, `t_a`, `lam_Z`, `e1PrimedSpinConn`,
     and `(e1AlphaFreeMinor)⁻¹`;
   - (1b) Generalized joint holomorphy of `e1SplitNorm` on `W ×ˢ (ball 0 R_dom ×ˢ ball 0 4)` for
     any `R_dom ≤ R₀, R_dom ≤ ρ', ρ' ≤ ρ`;
   - (1c) Joint holomorphy of `e1RadialPrimitive` and `e1PenroseInverse`;
   - (1d) Generalized joint holomorphy of `e1QuotientPullback` on any `(W_sub, O_sub, ε_sub, r_lo, r_hi)`;
   - (1e) Joint holomorphy and fiberwise negative-masslessness (`IsNegMasslessOn`) of `P_Z`;
   - (1f) Generalized uniform §E.4 holomorphic coboundary core on any compact `K_P ⊆ W_sub` and
     annulus `(r_lo, r_hi) ⊇ [5/6, 6/5]` (including the `(5/6) < ‖z 2‖` overlap guarantee and
     pointwise-in-`p` uniform `C_cob * M` bound);
2. Clause (3) of `T_e_5_filtration_families`: `JetCongruent N` Taylor reduction compatibility for
   1-parameter holomorphic families (`P = ℂ`, `0 ∈ W`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Stage 4b helper theorem: holomorphic parameter families core (`t_a`, `lam_Z`, `e1PrimedSpinConn`,
`(e1AlphaFreeMinor)⁻¹`, generalized `e1SplitNorm`, `u_a`, `K_Z`, generalized pullback, `P_Z`
holomorphy & masslessness, generalized uniform §E.4 coboundary core) and `JetCongruent N`
compatibility. -/
def T_e_5_param_core : Prop :=
  -- (1) Holomorphic parameter families core
  (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
      (W : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
      (E : P → Point → Matrix Index Index ℂ)
      (R₀ r ε : ℝ)
      (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
      (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
      (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
    -- (1a) Parallel frame `t_a^{(1)}, t_a`, `lam_Z`, primed spin connection, and `(e1AlphaFreeMinor)⁻¹`
    (((∀ a : Bool,
        AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
          e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
          (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) ∧
        AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
          e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
          (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a))) ∧
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
        e1QuotientLineTrans (g q.1) (E q.1) (φ q.1) (Γ q.1) q.2)
        (W ×ˢ O_in)) ∧
      (∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point =>
        e1PrimedSpinConn (g q.1) (E q.1) q.2 m i j) (W ×ˢ ball (0 : Point) ρ)) ∧
      (∀ a i j, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
        (e1AlphaFreeMinor (E q.1) a q.2)⁻¹ i j)
        (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)))) ∧
    -- (1b) Generalized `e1SplitNorm` analyticity
    (∀ (R_dom ρ' : ℝ) (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ),
      R_dom ≤ R₀ → R_dom ≤ ρ' → ρ' ≤ ρ →
      (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ')) →
      ∀ a A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
        e1SplitNorm (g q.1) (E q.1) (ψ q.1) a A q.2)
        (W ×ˢ (ball (0 : Point) R_dom ×ˢ ball (0 : ℂ) 4))) ∧
    -- (1c) `e1RadialPrimitive` and `e1PenroseInverse` joint analyticity
    (∀ (ρ' : ℝ) (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ →
      (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ')) →
      (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
          e1RadialPrimitive (g q.1) (E q.1) (Γ q.1) (ψ q.1) a q.2.1 q.2.2)
          (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a))) ∧
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
        e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1) (ψ q.1) q.2)
        (W ×ˢ O_in)) ∧
    -- (1d) Generalized `e1QuotientPullback` joint analyticity
    (∀ (W_sub : Set P) (O_sub : Set (Fin 3 → ℂ)) (ε_sub r_lo r_hi : ℝ),
      W_sub ⊆ W → ε_sub ≤ ε → r_hi ≤ 2 →
      (∀ p ∈ W_sub, ∀ x ∈ ball (0 : Point) ε_sub, ∀ ζ : ℂ, r_lo < ‖ζ‖ → ‖ζ‖ < r_hi →
        H p false (x, ζ) ∈ O_sub ∧ H p false (x, ζ) ∈ U_in false) →
      ∀ (b : P → (Fin 3 → ℂ) → ℂ),
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W_sub ×ˢ O_sub) →
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
          e1QuotientPullback (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2)
          (W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi}))) ∧
    -- (1e) Joint holomorphy and negative-masslessness of `P_Z`
    (∀ (b : P → (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in) →
      (∀ B, AnalyticOnNhd ℂ (fun q : P × Point =>
        e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2 B)
        (W ×ˢ ball (0 : Point) ε)) ∧
      (∀ p ∈ W, IsNegMasslessOn (g p) (E p) ε
        (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p)))) ∧
    -- (1f) Generalized uniform §E.4 holomorphic coboundary core
    (∀ (W_sub : Set P) (O_sub : Set (Fin 3 → ℂ)) (ε_sub r_lo r_hi : ℝ),
      IsOpen W_sub → W_sub ⊆ W → W_sub.Nonempty →
      0 < ε_sub → ε_sub ≤ ε →
      (5 / 4 : ℝ)⁻¹ ≤ r_lo → r_lo < 5 / 6 →
      6 / 5 < r_hi → r_hi ≤ 5 / 4 →
      (∀ p ∈ W_sub, ∀ x ∈ ball (0 : Point) ε_sub, ∀ ζ : ℂ, r_lo < ‖ζ‖ → ‖ζ‖ < r_hi →
        H p false (x, ζ) ∈ O_sub ∧ H p false (x, ζ) ∈ U_in false) →
      ∀ K_P : Set P, IsCompact K_P → K_P ⊆ W_sub →
      ∃ (W₀ : Set P) (δ_e C_cob : ℝ),
        IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W_sub ∧ 0 < δ_e ∧ δ_e < ε_sub ∧ 0 < C_cob ∧
        (∀ a : Bool, e1QuotientBox δ_e (11 / 10 : ℝ) ⊆ U_in a) ∧
        (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
          φ p false true z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) → (5 / 6 : ℝ) < ‖z 2‖) ∧
        ∀ (b : P → (Fin 3 → ℂ) → ℂ),
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W_sub ×ˢ O_sub) →
          (∀ p ∈ W_sub, ∀ x ∈ ball (0 : Point) ε_sub, ∀ B,
            e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p) x B = 0) →
          (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
            e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
            (W₀ ×ˢ e1QuotientBox δ_e (11 / 10 : ℝ))) ∧
          (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
            φ p false true z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
            b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
                e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) true (φ p false true z) -
              e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) false z) ∧
          (∀ r_sub : ℝ, 0 < r_sub → r_sub ≤ δ_e → ∀ M : ℝ, 0 ≤ M →
            ∀ p ∈ W₀,
            (∀ x ∈ closedBall (0 : Point) r_sub,
              ∀ w : ℂ, (5 / 6 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 6 / 5 →
              ‖b p (H p false (x, w))‖ ≤ M) →
            ∀ a : Bool, ∀ z ∈ e1QuotientBox r_sub (11 / 10 : ℝ),
              ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) a z‖ ≤ C_cob * M))) ∧
  -- (2) Finite-jet Taylor reduction compatibility (`JetCongruent N`, manuscript L3729)
  (∀ (N : ℕ) (W : Set ℂ) (Λ : ℂ → ℂ) (g : ℂ → MetricField) (ρ : ℝ)
      (E : ℂ → Point → Matrix Index Index ℂ)
      (R₀ r ε : ℝ)
      (U : ℂ → Bool → Set (Fin 3 → ℂ)) (O : ℂ → Bool → Bool → Set (Fin 3 → ℂ))
      (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
      (φ : ℂ → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (H : ℂ → Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : ℂ → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    (0 : ℂ) ∈ W → IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
    (∀ (b₁ b₂ h : ℂ → (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => b₁ q.1 q.2) (W ×ˢ O_in) →
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => b₂ q.1 q.2) (W ×ˢ O_in) →
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => h q.1 q.2) (W ×ˢ O_in) →
      (∀ t ∈ W, ∀ z ∈ O_in, b₁ t z - b₂ t z = t ^ (N + 1) * h t z) →
      (∀ x ∈ ball (0 : Point) ε, ∀ B,
        JetCongruent N
          (fun t => e1CurvedContour2Chart (g t) (E t) (H t) (Γ t) (b₁ t) x B)
          (fun t => e1CurvedContour2Chart (g t) (E t) (H t) (Γ t) (b₂ t) x B)) ∧
      ∃ δ' : ℝ, 0 < δ' ∧ δ' < ε ∧
        ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
          JetCongruent N
            (fun t => e1CoboundaryCochain (g t) (E t) (H t) (Γ t) (b₁ t) a z)
            (fun t => e1CoboundaryCochain (g t) (E t) (H t) (Γ t) (b₂ t) a z)) ∧
    (∀ (ρ' : ℝ) (ψ₁ ψ₂ χ : ℂ → Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ →
      (∀ t ∈ W, IsNegMasslessOn (g t) (E t) ρ' (ψ₁ t) ∧
        IsNegMasslessOn (g t) (E t) ρ' (ψ₂ t) ∧ IsNegMasslessOn (g t) (E t) ρ' (χ t)) →
      (∀ B, AnalyticOnNhd ℂ (fun q : ℂ × Point => ψ₁ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ') ∧
        AnalyticOnNhd ℂ (fun q : ℂ × Point => ψ₂ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ') ∧
        AnalyticOnNhd ℂ (fun q : ℂ × Point => χ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ')) →
      (∀ t ∈ W, ∀ x ∈ ball (0 : Point) ρ', ∀ B, ψ₁ t x B - ψ₂ t x B = t ^ (N + 1) * χ t x B) →
      ∀ z ∈ O_in,
        JetCongruent N
          (fun t => e1PenroseInverse (g t) (E t) (φ t) (Γ t) (ψ₁ t) z)
          (fun t => e1PenroseInverse (g t) (E t) (φ t) (Γ t) (ψ₂ t) z)))

end ProjectiveTwistorEinsteinGerms.Cards
