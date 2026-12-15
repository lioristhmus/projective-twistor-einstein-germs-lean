module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_2_buffered_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Output of Proposition 7.3. Keep the joint separated quotient, the
common restriction used for both contour maps, and the actual representatives.
The final universal quantifier permits a representative of the free records
to be supplied after forming the quotient. -/
def HasEinsteinRegistrationFamilyV1 {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ) (Z : P → OrdinaryTuple Bool) : Prop :=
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
