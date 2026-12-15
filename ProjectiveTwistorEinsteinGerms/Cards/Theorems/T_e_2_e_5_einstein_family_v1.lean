module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_2_buffered_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Sections E.2, E.5, E.6. On a single open neighbourhood of a
nonempty compactum of Einstein parameters, choose the buffered parent and
its prescribed inner restriction together. The parallel factors, line transition,
split, radial primitive, Penrose operators, and both uniform coboundary
formulas use the resulting joint maps in both charts. -/
def T_e_2_e_5_einstein_family_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ),
    IsOpen W → IsCompact K → K.Nonempty → K ⊆ W →
    (∀ p ∈ W, IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧ IsRadialFrameOn (g p) ρ (E p) ∧
      ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor (Λ p) (g p) (E p) x A B C D = 0) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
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
                ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_b * M))

end ProjectiveTwistorEinsteinGerms.Cards
