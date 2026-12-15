module
public import Mathlib.Analysis.Calculus.VectorField

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_2_buffered_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- An integrable projective alpha distribution. Part one accepts a marked radial frame.
Part two constructs the frame from the bounded metric family.
Involutivity is only required on the germ of each normalized basis.
No Einstein, Weyl or relative line-flatness hypothesis is imposed.
The quotient is constructed by the initialized flow. Its chart equivalence has closed graph on the total space. -/
def T_e_2_integrable_separated_quotient_v5 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (g : P → MetricField),
    IsOpen W → IsCompact K → K.Nonempty → K ⊆ W →
    let Charts := fun (ρ : ℝ) (E : P → Point → Matrix Index Index ℂ) =>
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
        (∀ b ∈ V, (0 < R ∧
          ∀ a : Bool, ∀ z : Point × ℂ, z.1 ∈ ball (0 : Point) R → z.2 ∈ ball (0 : ℂ) 4 →
            (alphaFreeMinor (E b) a z).det ≠ 0 ∧
            (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm (g b) (E b) a A) z ∧
              alphaFree a (alphaFieldNorm (g b) (E b) a A z).1 = Pi.single A 1) ∧
            VectorField.lieBracket ℂ (alphaFieldNorm (g b) (E b) a 0)
              (alphaFieldNorm (g b) (E b) a 1) z = 0) ∧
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
          x ∈ O b a c ∧ φ b a c x = y)
    (∀ (ρ : ℝ) (E : P → Point → Matrix Index Index ℂ),
    (∀ p ∈ W,
      (0 < ρ ∧ ∀ x ∈ ball (0 : Point) ρ, (g p x).det ≠ 0) ∧
      IsRadialFrameOn (g p) ρ (E p) ∧
      ∀ a : Bool, ∀ᶠ z : Point × ℂ in 𝓝 ((0 : Point),(0 : ℂ)),
        let X := alphaFieldNorm (g p) (E p) a
        ∃ c d : ℂ, VectorField.lieBracket ℂ (X 0) (X 1) z =
          c • X 0 z + d • X 1 z) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    Charts ρ E) ∧
    ∀ ρ M : ℝ, 0 < ρ →
      (∀ p ∈ W, g p 0 = metric) →
      (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball 0 ρ)) →
      (∀ p ∈ W, ∀ z ∈ ball (0 : Point) ρ, (∀ a b, g p z a b = g p z b a) ∧
        (g p z).det ≠ 0 ∧ ∀ a b, ‖g p z a b‖ ≤ M ∧ ‖(g p z)⁻¹ a b‖ ≤ M) →
      (∀ p ∈ W, ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
        ∀ F, IsRadialFrameOn (g p) δ F →
        ∀ a : Bool, ∀ᶠ z : Point × ℂ in 𝓝 ((0 : Point),(0 : ℂ)),
          let X := alphaFieldNorm (g p) F a
          ∃ c d : ℂ, VectorField.lieBracket ℂ (X 0) (X 1) z = c • X 0 z + d • X 1 z) →
      ∃ (δ : ℝ) (E : P → Point → Matrix Index Index ℂ), 0 < δ ∧ δ ≤ ρ ∧
        (∀ p ∈ W, IsRadialFrameOn (g p) δ (E p)) ∧
        (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball 0 δ)) ∧
        Charts δ E

end ProjectiveTwistorEinsteinGerms.Cards
