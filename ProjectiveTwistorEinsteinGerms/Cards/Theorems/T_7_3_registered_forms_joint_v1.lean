module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- In the same ordinary family, read the physical one-form and volume
coefficient on the initialized sections. They are jointly holomorphic on
the common inner domains, independently of how the descent was chosen. -/
def T_7_3_registered_forms_joint_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ) (Z : P → OrdinaryTuple Bool),
    HasEinsteinRegistrationFamilyV1 W K Λ g ρ E ψ Z →
    ∃ (I : Set P) (U : Bool → Set (Fin 3 → ℂ)) (O : Set (Fin 3 → ℂ)),
      IsOpen I ∧ K ⊆ I ∧ I ⊆ W ∧ (∀ a, IsOpen (U a)) ∧ IsOpen O ∧
      (∀ a : Bool, ∀ ζ ∈ closedBall (0 : ℂ) (11 / 10 : ℝ), (![0,0,ζ] : Fin 3 → ℂ) ∈ U a) ∧
      (∀ ζ : ℂ, (5/4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5/4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
      (∀ p ∈ I, (∀ a, U a ⊆ (Z p).U a) ∧ O ⊆ (Z p).O false true ∧
        ∀ z ∈ O, (Z p).φ false true z ∈ U true) ∧
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).φ false true q.2) (I ×ˢ O) ∧
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).lam false true q.2) (I ×ˢ O) ∧
      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).β false true q.2) (I ×ˢ O) ∧
      ∀ a : Bool,
        (∀ p ∈ I, ∀ z ∈ U a,
          (∀ j : Fin 3, (Z p).τ a z (Pi.single j 1) =
            alphaThetaForm (g p) (E p) a (alphaSection a z) (alphaSectionVec a j)) ∧
          (Z p).aK a z = (if a then (1 : ℂ) else -1) * ((E p (alphaSection a z).1)⁻¹).det *
            (alphaFreeMinor (E p) a (alphaSection a z)).det) ∧
        (∀ j : Fin 3, AnalyticOnNhd ℂ
          (fun q : P × (Fin 3 → ℂ) => (Z q.1).τ a q.2 (Pi.single j 1)) (I ×ˢ U a)) ∧
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).aK a q.2) (I ×ˢ U a)

end ProjectiveTwistorEinsteinGerms.Cards
