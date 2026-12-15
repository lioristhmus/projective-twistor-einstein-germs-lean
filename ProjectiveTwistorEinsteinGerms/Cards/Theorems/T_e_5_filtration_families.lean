module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

/-!
# Theorem E.1 (Stage 4): §E.5 Filtration Preservation, Finite-Jet Determination & Taylor Reduction
# Compatibility, Holomorphic Parameter Families, and Flat Minkowski Non-Vacuity
# (manuscript Appendix E §E.5, L3712–3730)

1. **§E.5 Ideal filtration preservation**:
   - Implication from `∀ k < n, iteratedFDeriv ℂ k f 0 = 0` to `e1SpatialVanishes n f`, and from
     `e1SpatialVanishes n f` (resp. `e1LineNormalVanishesOn n S f`) to vanishing of directional
     ray derivatives `iteratedDeriv k` for all `k < n`;
   - `P_Z` sends line-normal order `n` (`e1LineNormalVanishesOn n {(4/3)⁻¹ < ‖ζ‖ < 4/3} b`) to
     spatial order `n` (`e1FieldVanishes n (P_Z b)`);
   - `K_Z` sends spatial order `n` (`e1FieldVanishes n ψ`) to line-normal order `n`
     (`e1LineNormalVanishesOn n {(4/3)⁻¹ < ‖ζ‖ < 4/3} (K_Z ψ)`); in particular, two massless fields
     with the same spatial `n`-jet at `0` produce `K_Z`-representatives with the same line-normal
     `n`-jet along `ℓ_0` (no field Taylor order above `n` is used);
   - §E.4 `e1CoboundaryCochain` preserves line-normal order `n` on `ball 0 (11 / 10)`.
2. **Holomorphic parameter families (§E.5 L3726–3729)**:
   For any `IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ` (with parameter-dependent
   fiber domains `U p`, `O p` containing fixed inner open domains `U_in`, `O_in`):
   - (2a) `t_a^{(1)}`, `t_a`, `lam_Z` are jointly analytic on `W ×ˢ (ball 0 (2 * r) ×ˢ U_in a)`
     and `W ×ˢ O_in`;
   - (2b) For any jointly analytic family of negative massless fields `ψ_p`, `e1SplitNorm`, `u_a`,
     and `K_Z[p](ψ_p p)` are jointly analytic;
   - (2c) For any jointly analytic family of overlap cocycles `b_p` on `W ×ˢ O_in`, `P_Z[p](b_p p)`
     is jointly analytic on `W ×ˢ ball 0 ε`; on any compact `K_P ⊆ W`, there exist uniform
     `(W₀, δ', C_cob)` such that whenever `P_Z[p](b_p p) = 0`, `e1CoboundaryCochain[p](b_p p) a`
     is jointly analytic on `W₀ ×ˢ e1QuotientBox δ' (11 / 10)`, satisfies the coboundary identity,
     and obeys the uniform bound `≤ C_cob * M`;
   - (2d) Uniform holomorphic-family left-inverse `K_Z[p](P_Z[p](b p)) - b p = δ_Z v_p`: on any
     compact `K_P ⊆ W`, there exist uniform `(W₀, O_shrunk, δ'', C_d, C_b)` such that for every
     jointly analytic `b` on `W ×ˢ O_in`, `K_Z[p](P_Z[p](b p))` is jointly analytic on
     `W₀ ×ˢ O_shrunk`, `v_p := e1CoboundaryCochain[p](K_Z[p](P_Z[p](b p)) - b p)` is jointly
     analytic on `W₀ ×ˢ e1QuotientBox δ'' (11 / 10)`, satisfies the exact `lam_Z^6`-coboundary
     identity, and obeys both the `d`-norm bound `≤ C_d * M` and the direct `b`-norm bound
     `≤ C_b * M`.
3. **Finite-jet Taylor reduction compatibility (`JetCongruent N`, manuscript L3729)**:
   For 1-parameter holomorphic families (`P = ℂ`, `0 ∈ W`), congruence modulo `ε^(N+1)` on the input
   (`b₁ - b₂ = ε^(N+1) h` on `W ×ˢ O_in`, resp. `ψ₁ - ψ₂ = ε^(N+1) χ`) implies `JetCongruent N` of
   the outputs `P_Z[ε](b₁ ε)` vs `P_Z[ε](b₂ ε)`, `K_Z[ε](ψ₁ ε)` vs `K_Z[ε](ψ₂ ε)`, and
   `e1CoboundaryCochain[ε](b₁ ε)` vs `e1CoboundaryCochain[ε](b₂ ε)`.
4. **Flat Minkowski non-vacuity and coincidence with `residueFlatContourMinus`**:
   `(0, e1FlatMetric, 6, e1FlatFrame)` with `(6, 1, 1/8, e1FlatU, e1FlatO, e1FlatPhi, e1FlatH, e1FlatGamma)`
   satisfies `IsMarkedNormalEinsteinOn`, `IsRadialFrameOn`, `IsE2ShortLeafData`, and
   `IsHoloShortLeafFamily` (as a constant 1-parameter family), has trivial parallel frames `t_a = 1`
   and `lam_Z z = (z 2)⁻¹`, and `e1CurvedContour2Chart` coincides identically with
   `residueFlatContourMinus`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Stage 4 main theorem: §E.5 filtration preservation, finite-jet determination, holomorphic
parameter families with parameter-varying domains and uniform left-inverse/coboundary bounds,
`JetCongruent N` Taylor reduction compatibility, and explicit flat Minkowski non-vacuity matching
`residueFlatContourMinus`. -/
def T_e_5_filtration_families : Prop :=
  -- (1) §E.5 Filtration preservation & finite-jet determination
  (∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
      (R₀ r ε : ℝ)
      (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
      (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E → R₀ ≤ ρ →
    IsE2ShortLeafData g E R₀ r ε U O φ H Γ →
    -- (1a) `P_Z` preserves vanishing order `n`: `I_ℓ^n → m^n`
    (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ b (O false true) →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
      e1FieldVanishes n (e1CurvedContour2Chart g E H Γ b)) ∧
    -- (1b) `K_Z` preserves vanishing order `n`: `m^n → I_ℓ^n` (and hence finite-jet determination)
    (∀ (n : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
      e1FieldVanishes n ψ →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
        (e1PenroseInverse g E φ Γ ψ)) ∧
    (∀ (n : ℕ) (ρ' : ℝ) (ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ₁ → IsNegMasslessOn g E ρ' ψ₂ →
      e1FieldVanishes (n + 1) (fun x B => ψ₁ x B - ψ₂ x B) →
      e1LineNormalVanishesOn (n + 1) {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
        (fun z => e1PenroseInverse g E φ Γ ψ₁ z - e1PenroseInverse g E φ Γ ψ₂ z)) ∧
    -- (1c) §E.4 `e1CoboundaryCochain` preserves vanishing order `n`: `I_ℓ^n → I_ℓ^n`
    (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ b (O false true) →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
      ∀ a : Bool, e1LineNormalVanishesOn n (ball (0 : ℂ) (11 / 10 : ℝ))
        (e1CoboundaryCochain g E H Γ b a)) ∧
    -- (1d) Vanishing-order implications via `iteratedFDeriv` and directional ray derivatives
    (∀ (n : ℕ) (r_a : ℝ) (f : Point → ℂ), 0 < r_a → AnalyticOnNhd ℂ f (ball (0 : Point) r_a) →
      ((∀ k < n, iteratedFDeriv ℂ k f 0 = 0) → e1SpatialVanishes n f) ∧
      (e1SpatialVanishes n f → ∀ v : Point, ∀ k < n,
        iteratedDeriv k (fun t : ℂ => f (t • v)) 0 = 0)) ∧
    (∀ (n : ℕ) (S : Set ℂ) (f : (Fin 3 → ℂ) → ℂ), IsOpen S →
      (∀ ζ ∈ S, AnalyticAt ℂ f ![0, 0, ζ]) →
      e1LineNormalVanishesOn n S f →
      ∀ ζ ∈ S, ∀ w : Fin 2 → ℂ, ∀ k < n,
        iteratedDeriv k (fun t : ℂ => f ![t * w 0, t * w 1, ζ]) 0 = 0)) ∧
  -- (2) §E.5 Holomorphic parameter families on parameter-dependent domains `(U p, O p)` with inner `(U_in, O_in)`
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
    -- (2a) Joint holomorphy of parallel frame `t_a^{(1)}, t_a` and `lam_Z`
    ((∀ a : Bool,
        AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
          e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
          (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) ∧
        AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
          e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
          (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a))) ∧
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
        e1QuotientLineTrans (g q.1) (E q.1) (φ q.1) (Γ q.1) q.2)
        (W ×ˢ O_in)) ∧
    -- (2b) Joint holomorphy of `e1SplitNorm`, `u_a`, and `K_Z` for holomorphic field families
    (∀ (ρ' : ℝ) (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ →
      (∀ p ∈ W, IsNegMasslessOn (g p) (E p) ρ' (ψ p)) →
      (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ')) →
      (∀ a A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
          e1SplitNorm (g q.1) (E q.1) (ψ q.1) a A q.2)
          (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4))) ∧
      (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
          e1RadialPrimitive (g q.1) (E q.1) (Γ q.1) (ψ q.1) a q.2.1 q.2.2)
          (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a))) ∧
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
        e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1) (ψ q.1) q.2)
        (W ×ˢ O_in)) ∧
    -- (2c) Joint holomorphy of `P_Z` and uniform compact domain/bound for §E.4 kernel coboundary
    (∀ (b : P → (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in) →
      ∀ B, AnalyticOnNhd ℂ (fun q : P × Point =>
        e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2 B)
        (W ×ˢ ball (0 : Point) ε)) ∧
    (∀ K_P : Set P, IsCompact K_P → K_P ⊆ W →
      ∃ (W₀ : Set P) (δ' C_cob : ℝ),
        IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W ∧ 0 < δ' ∧ δ' < ε ∧ 0 < C_cob ∧
        (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U_in a) ∧
        ∀ (b : P → (Fin 3 → ℂ) → ℂ),
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in) →
          (∀ p ∈ W, ∀ x ∈ ball (0 : Point) ε, ∀ B,
            e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p) x B = 0) →
          (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
            e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
            (W₀ ×ˢ e1QuotientBox δ' (11 / 10 : ℝ))) ∧
          (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
            φ p false true z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
            b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
                e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) true (φ p false true z) -
              e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) false z) ∧
          (∀ M : ℝ, 0 ≤ M →
            (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ',
              ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
              ‖b p (H p false (x, ζ))‖ ≤ M) →
            ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
              ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) a z‖ ≤ C_cob * M)) ∧
    -- (2d) Uniform holomorphic-family left-inverse `K_Z[p](P_Z[p](b p)) - b p = δ_Z v_p` with uniform bounds
    (∀ K_P : Set P, IsCompact K_P → K_P ⊆ W →
      ∃ (W₀ : Set P) (O_shrunk : Set (Fin 3 → ℂ)) (δ'' C_d C_b : ℝ),
        IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W ∧
        IsOpen O_shrunk ∧ O_shrunk ⊆ O_in ∧
        0 < δ'' ∧ δ'' < ε ∧ 0 < C_d ∧ 0 < C_b ∧
        (∀ a : Bool, e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ U_in a) ∧
        (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
          φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_shrunk) ∧
        ∀ (b : P → (Fin 3 → ℂ) → ℂ),
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in) →
          let KPb : P → (Fin 3 → ℂ) → ℂ := fun p =>
            e1PenroseInverse (g p) (E p) (φ p) (Γ p)
              (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
          let d : P → (Fin 3 → ℂ) → ℂ := fun p z => KPb p z - b p z
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => KPb q.1 q.2) (W₀ ×ˢ O_shrunk) ∧
          (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
            e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (d q.1) a q.2)
            (W₀ ×ˢ e1QuotientBox δ'' (11 / 10 : ℝ))) ∧
          (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
            φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
            KPb p z - b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
                e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) true (φ p false true z) -
              e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) false z) ∧
          (∀ M : ℝ, 0 ≤ M →
            (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ'',
              ∀ ζ : ℂ, (50 / 41 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 50 / 41 →
              ‖d p (H p false (x, ζ))‖ ≤ M) →
            ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
              ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_d * M) ∧
          (∀ M : ℝ, 0 ≤ M →
            (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) (ε / 2),
              ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
              ‖b p (H p false (x, ζ))‖ ≤ M) →
            ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
              ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_b * M))) ∧
  -- (3) Finite-jet Taylor reduction compatibility (`JetCongruent N`, manuscript L3729)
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
          (fun t => e1PenroseInverse (g t) (E t) (φ t) (Γ t) (ψ₂ t) z))) ∧
  -- (4) Flat Minkowski non-vacuity and exact coincidence with `residueFlatContourMinus`
  (IsMarkedNormalEinsteinOn 0 e1FlatMetric 6 ∧
    IsRadialFrameOn e1FlatMetric 6 e1FlatFrame ∧
    IsE2ShortLeafData e1FlatMetric e1FlatFrame 6 1 (1 / 8 : ℝ)
      e1FlatU e1FlatO e1FlatPhi e1FlatH e1FlatGamma ∧
    IsHoloShortLeafFamily (Set.univ : Set ℂ) (fun _ => 0) (fun _ => e1FlatMetric) 6
      (fun _ => e1FlatFrame) 6 1 (1 / 8 : ℝ)
      (fun _ => e1FlatU) (fun _ => e1FlatO) e1FlatU (e1FlatO false true)
      (fun _ => e1FlatPhi) (fun _ => e1FlatH) (fun _ => e1FlatGamma) ∧
    (∀ a lam z, e1ParallelFactor1 e1FlatMetric e1FlatFrame e1FlatGamma a lam z = 1 ∧
      e1ParallelFactor6 e1FlatMetric e1FlatFrame e1FlatGamma a lam z = 1) ∧
    (∀ z, e1QuotientLineTrans e1FlatMetric e1FlatFrame e1FlatPhi e1FlatGamma z = (z 2)⁻¹) ∧
    (∀ (b : (Fin 3 → ℂ) → ℂ) (x : Point) (B : Fin 4 → SpinIndex),
      e1CurvedContour2Chart e1FlatMetric e1FlatFrame e1FlatH e1FlatGamma b x B =
        residueFlatContourMinus (fun q => b ![q.1 0, q.1 1, q.2]) (fun A A' => x (A, A')) B))

end ProjectiveTwistorEinsteinGerms.Cards
