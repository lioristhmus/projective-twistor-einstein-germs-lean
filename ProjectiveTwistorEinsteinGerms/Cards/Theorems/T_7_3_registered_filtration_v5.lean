module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology Matrix

/-- The very quotient and cocycle in a given registration carry the two
spatial filtrations, the kernel cochain, uniform left-inverse estimates and
descent to every lifted finite parameter Taylor neighbourhood. -/
def T_7_3_registered_filtration_v5 : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ) (Z : P → OrdinaryTuple Bool),
    HasEinsteinRegistrationFamilyV1 W K Λ g ρ E ψ Z →
    ∃ (V : Set P) (R s t r M : ℝ)
      (Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < t ∧ 4 * t ≤ s ∧ s ≤ R ∧ R ≤ ρ ∧
      (∀ b a p, H b a p = alphaProj a (Ψ b a (-alphaFree a p.1) p)) ∧
      (∀ b a y z, Γ b a y z = Ψ b a y (alphaSection a z)) ∧
      (∀ a A,
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaFieldNorm (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) ∧
        AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaRelConn (g q.1) (E q.1) a A q.2)
          (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
      (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 a q.2.1 q.2.2)
        (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2))))) ∧
      (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
        (V ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)))) ∧
      (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
        (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ
          {z : Fin 3 → ℂ | ‖z 0‖ < s ∧ ‖z 1‖ < s ∧ ‖z 2‖ < 7 / 2}))) ∧
      0 < r ∧ 1 ≤ M ∧ 2 * r ≤ t / 2 ∧ (M + 1) * r ≤ t / 2 ∧ M * r < 1 / 16 ∧
      let U := fun b => e2BufferedUV1 r M (Γ b)
      let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
      let φ := fun b => e2BufferedPhiV1 (H b)
      (∀ b ∈ V, HasFlatCommutingAlpha (g b) (E b) R ∧
        IsShortLeafQuotient (g b) (E b) R r (U b) (O b) (φ b) (Ψ b) (H b) (Γ b)
          (e1QuotientSkyLine (H b))) ∧
      (∀ b ∈ V, ∀ a, ∀ ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ), Γ b a 0 ![0,0,ζ] = (0,ζ)) ∧
      (∀ a, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ U q.1 a}) ∧
      (∀ a c, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ O q.1 a c} ∧
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 a c q.2)
          {q | q.1 ∈ V ∧ q.2 ∈ O q.1 a c}) ∧
      (∀ G : Bool → Set (P × (Fin 3 → ℂ)), (∀ c, IsOpen (G c)) → ∀ a,
        IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧
          ∃ c, q.2 ∈ O q.1 a c ∧ (q.1, φ q.1 a c q.2) ∈ G c}) ∧
      (∀ a c, ∀ b ∈ V, ∀ x ∈ U b a, ∀ y ∈ U b c,
        ∀ u : ℕ → P × (Fin 3 → ℂ), (∀ n, (u n).1 ∈ V ∧ (u n).2 ∈ O (u n).1 a c) →
        Tendsto u atTop (𝓝 (b,x)) →
        Tendsto (fun n => φ (u n).1 a c (u n).2) atTop (𝓝 y) →
        x ∈ O b a c ∧ φ b a c x = y) ∧
    let U' : P → Bool → Set (Fin 3 → ℂ) := fun b a =>
      {z ∈ U b a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
    let O' : P → Bool → Bool → Set (Fin 3 → ℂ) := fun b a c =>
      {z ∈ O b a c | z ∈ U' b a ∧ φ b a c z ∈ U' b c}
    ∃ (I : Set P) (ε : ℝ) (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ)),
      K ⊆ I ∧ I ⊆ V ∧ 0 < ε ∧ ε < r / 2 ∧
      IsHoloShortLeafFamily I Λ g ρ E R (r / 2) ε U' O' U_in O_in φ H Γ ∧
        (∀ u ∈ I,
          -- (1a) `P_Z` preserves vanishing order `n`: `I_ℓ^n → m^n`
          (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
            DifferentiableOn ℂ b ((O' u) false true) →
            e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
            e1FieldVanishes n (e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) b)) ∧
          -- (1b) `K_Z` preserves vanishing order `n`: `m^n → I_ℓ^n` (and hence finite-jet determination)
          (∀ (n : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
            R ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g u) (E u) ρ' ψ →
            e1FieldVanishes n ψ →
            e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
              (e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ)) ∧
          (∀ (n : ℕ) (ρ' : ℝ) (ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ),
            R ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g u) (E u) ρ' ψ₁ → IsNegMasslessOn (g u) (E u) ρ' ψ₂ →
            e1FieldVanishes (n + 1) (fun x B => ψ₁ x B - ψ₂ x B) →
            e1LineNormalVanishesOn (n + 1) {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
              (fun z => e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ₁ z - e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ₂ z)) ∧
          -- (1c) §(E u).4 `e1CoboundaryCochain` preserves vanishing order `n`: `I_ℓ^n → I_ℓ^n`
          (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
            DifferentiableOn ℂ b ((O' u) false true) →
            e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
            ∀ a : Bool, e1LineNormalVanishesOn n (ball (0 : ℂ) (11 / 10 : ℝ))
              (e1CoboundaryCochain (g u) (E u) (H u) (Γ u) b a)) ∧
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
        (
          -- (2a) Joint holomorphy of parallel frame `t_a^{(1)}, t_a` and `lam_Z`
          ((∀ a : Bool,
              AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
                (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a)) ∧
              AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
                (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a))) ∧
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
              e1QuotientLineTrans (g q.1) (E q.1) (φ q.1) (Γ q.1) q.2)
              (I ×ˢ O_in)) ∧
          -- (2b) Joint holomorphy of `e1SplitNorm`, `u_a`, and `K_Z` for holomorphic field families
          (∀ (ρ' : ℝ) (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ),
            R ≤ ρ' → ρ' ≤ ρ →
            (∀ p ∈ I, IsNegMasslessOn (g p) (E p) ρ' (ψ p)) →
            (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ')) →
            (∀ a A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
                e1SplitNorm (g q.1) (E q.1) (ψ q.1) a A q.2)
                (I ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
            (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                e1RadialPrimitive (g q.1) (E q.1) (Γ q.1) (ψ q.1) a q.2.1 q.2.2)
                (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a))) ∧
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
              e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1) (ψ q.1) q.2)
              (I ×ˢ O_in)) ∧
          -- (2c) Joint holomorphy of `P_Z` and uniform compact domain/bound for §E.4 kernel coboundary
          (∀ (b : P → (Fin 3 → ℂ) → ℂ),
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
            ∀ B, AnalyticOnNhd ℂ (fun q : P × Point =>
              e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2 B)
              (I ×ˢ ball (0 : Point) ε)) ∧
          (∀ K_P : Set P, IsCompact K_P → K_P ⊆ I →
            ∃ (W₀ : Set P) (δ' C_cob : ℝ),
              IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ I ∧ 0 < δ' ∧ δ' < ε ∧ 0 < C_cob ∧
              (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U_in a) ∧
              ∀ (b : P → (Fin 3 → ℂ) → ℂ),
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                (∀ p ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                  e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p) x B = 0) →
                (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                  e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
                  (W₀ ×ˢ e1QuotientBox δ' (11 / 10 : ℝ))) ∧
                (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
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
          (∀ K_P : Set P, IsCompact K_P → K_P ⊆ I →
            ∃ (W₀ : Set P) (O_shrunk : Set (Fin 3 → ℂ)) (δ'' C_d C_b : ℝ),
              IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ I ∧
              IsOpen O_shrunk ∧ O_shrunk ⊆ O_in ∧
              0 < δ'' ∧ δ'' < ε ∧ 0 < C_d ∧ 0 < C_b ∧
              (∀ a : Bool, e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ U_in a) ∧
              (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
                φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_shrunk) ∧
              ∀ (b : P → (Fin 3 → ℂ) → ℂ),
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                let KPb : P → (Fin 3 → ℂ) → ℂ := fun p =>
                  e1PenroseInverse (g p) (E p) (φ p) (Γ p)
                    (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
                let d : P → (Fin 3 → ℂ) → ℂ := fun p z => KPb p z - b p z
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => KPb q.1 q.2) (W₀ ×ˢ O_shrunk) ∧
                (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                  e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (d q.1) a q.2)
                  (W₀ ×ˢ e1QuotientBox δ'' (11 / 10 : ℝ))) ∧
                (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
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
        (
          (∀ (p : P), p ∈ I → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
            (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
            ∀ x ∈ ball (0 : Point) ε, ∀ B,
              h5JetEq N p
                (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B)
                (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B)) ∧
          (∀ (p : P), p ∈ I → ∀ (N : ℕ) (ρ' : ℝ) (ψ ξ : P → Point → (Fin 4 → SpinIndex) → ℂ),
            R ≤ ρ' → ρ' ≤ ρ →
            (∀ u ∈ I, IsNegMasslessOn (g u) (E u) ρ' (ψ u) ∧ IsNegMasslessOn (g u) (E u) ρ' (ξ u)) →
            (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ') ∧
              AnalyticOnNhd ℂ (fun q : P × Point => ξ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ')) →
            (∀ x ∈ ball (0 : Point) ρ', ∀ B, h5JetEq N p (fun u => ψ u x B) (fun u => ξ u x B)) →
            ∀ z ∈ O_in,
              h5JetEq N p
                (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ψ u) z)
                (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ξ u) z)) ∧
          ∀ K : Set P, IsCompact K → K ⊆ I →
            ∃ (W : Set P) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < δ ∧ δ < ε ∧
              (∀ a, e1QuotientBox δ (11/10) ⊆ U_in a) ∧
              ∀ (p : P), p ∈ W → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
                (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                  e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B = 0) →
                (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                  e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B = 0) →
                (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
                ∀ a : Bool, ∀ z ∈ e1QuotientBox δ (11/10),
                  h5JetEq N p
                    (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (b u) a z)
                    (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (c u) a z)) ∧
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).β false true q.2) (I ×ˢ O_in) ∧
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).lam false true q.2) (I ×ˢ O_in) ∧
        (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O_in →
          ∃ L : ℝ, ∀ p ∈ K, ∀ z ∈ C, ‖(Z p).β false true z‖ ≤ L) ∧
        ∀ p ∈ I,
          let A := Z p
          A.U = U' p ∧ A.O = O' p ∧ A.φ = φ p ∧ A.ℓ = e1QuotientSkyLine (H p) ∧
          A.lam = e1TwoChartBundleTrans (g p) (E p) (φ p) (Γ p) ∧
          A.β = e1TwoChartCocycle (g p) (E p) (φ p) (Γ p)
            (e1PenroseInverse (g p) (E p) (φ p) (Γ p) (ψ p)) ∧
          IsNormalizedQuotientOrdinary (Λ p) (g p) ρ (E p) R (r/2) ε
            A.U A.O A.φ (H p) (Γ p) A.aK A.τ A.β A.κ ∧
          IsOrdinaryTuple (Λ p) A ∧
          (∀ a, ∀ z ∈ A.U a, ∀ y ∈ ball (0 : Fin 2 → ℂ) r,
            let t₁ := e1ParallelFactor1 (g p) (E p) (Γ p) a y z
            let q := Γ p a y z
            let dH := fderiv ℂ (H p a) q
            (∀ w : Point × ℂ, t₁ ^ 2 * alphaThetaForm (g p) (E p) a q w = A.τ a z (dH w)) ∧
            ∀ w₀ w₁ w₂ : Point × ℂ,
              t₁ ^ 4 * alphaThreeForm (g p) (E p) a q w₀ w₁ w₂ =
                A.aK a z * (Matrix.of ![dH w₀,dH w₁,dH w₂]).det) ∧
          (∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex,
            e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (A.β false true) x B = ψ p x B) ∧
          (∀ n : ℕ, e1FieldVanishes n (ψ p) →
            e1LineNormalVanishesOn n {ζ : ℂ | (4/3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4/3} (A.β false true)) ∧
          IsOrdinaryDecodedRecords (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ
            (germPlusRecord (Λ p) (g p)) (negMasslessFreeRecord (ψ p)) ∧
          IsOriginalInput (ordinaryTupleDecodeInput (Λ p) A) ∧
          generationPlus (ordinaryTupleDecodeInput (Λ p) A) = germPlusRecord (Λ p) (g p) ∧
          generationMinus (ordinaryTupleDecodeInput (Λ p) A) = negMasslessFreeRecord (ψ p) ∧
          ∀ a : OriginalInputRep, IsOriginalInput a →
            germPlusRecord (Λ p) (g p) = generationPlus a →
            negMasslessFreeRecord (ψ p) = generationMinus a →
            IsOrdinaryRegisteredObj (Λ p) a A ∧
            OriginalInputEquiv (ordinaryTupleDecodeInput (Λ p) A) a ∧
            OriginalInputEquiv a (ordinaryTupleDecodeInput (Λ p) A) ∧
            OrdinaryTupleComparable A (ordinaryRegister (Λ p) a) ∧
            OrdinaryTupleComparable (ordinaryRegister (Λ p) a) A

end ProjectiveTwistorEinsteinGerms.Cards
end
