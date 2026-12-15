module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_scaled_negative_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology
open Filter
open FixedTangent PlaneWaves CoordinateFields Metric

/-- The registration from the same pure-positive background. Its
finite recurrence is specified with prescribed free part and lower
jets alone. At every order the solution exists, the linearized field
gives it, and the single registered representative is K on its jet.
All extensions through that order give the same normal coefficients. -/
def T_7_3_same_finite_registration_v6 : Prop :=
  let Jet := fun (r : ℕ) => (Fin 4 → SpinIndex) →
    ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ
  let fieldJet := fun (ψ : Point → (Fin 4 → SpinIndex) → ℂ)
      (r : ℕ) (B : Fin 4 → SpinIndex) => iteratedFDeriv ℂ r (fun x => ψ x B) 0
  let ann := {ζ : ℂ | (4/3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4/3}
  let Realizes := fun (g : MetricField) (E : Point → Matrix Index Index ℂ) (ρ : ℝ)
      (A : OrdinaryTuple Bool) (ψ₀ : Point → (Fin 4 → SpinIndex) → ℂ)
      (u : ∀ k : ℕ, Spinor.FreeMinus ℂ k) =>
    ∃ (R r ε : ℝ) (H : Bool → Point × ℂ → Fin 3 → ℂ)
         (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
       IsE2ShortLeafData g E R r ε A.U A.O A.φ H Γ ∧
       A.ℓ = e1QuotientSkyLine H ∧ A.lam = e1TwoChartBundleTrans g E A.φ Γ ∧
      A.β false true = e1PenroseInverse g E A.φ Γ ψ₀ ∧
      ∃ step : ∀ r : ℕ, (∀ k : ℕ, k < r → (Fin 4 → SpinIndex) →
            ContinuousMultilinearMap ℂ (fun _ : Fin k => Point) ℂ) →
          Spinor.FreeMinus ℂ r → (Fin 4 → SpinIndex) → ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ,
        (∀ (r : ℕ) (δ : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
          (0 < δ ∧ (∀ B, AnalyticOnNhd ℂ (fun x => ψ x B) (ball (0 : Point) δ)) ∧
              IsSymmSpin4 ψ (ball (0 : Point) δ) ∧
              ∀ m : ℕ, m + 1 = r → ∀ (A : SpinIndex) (B : Fin 3 → SpinIndex),
                AnalyticAt ℂ (fun x => e1MasslessDiv g E ψ x A B) 0 ∧
                iteratedFDeriv ℂ m (fun x => e1MasslessDiv g E ψ x A B) 0 = 0) →
          step r (fun k _ B => iteratedFDeriv ℂ k (fun x => ψ x B) 0)
            (negMasslessFreeRecord ψ r) = fun B => iteratedFDeriv ℂ r (fun x => ψ x B) 0) ∧
        ∀ N : ℕ,
        let Solves := fun j : (∀ k : ℕ, k ≤ N → Jet k) =>
          ∀ k : ℕ, ∀ h : k ≤ N, j k h =
            step k (fun l hl => j l ((le_of_lt hl).trans h)) (u k)
        (∃! j, Solves j) ∧
        Solves (fun k _ => fieldJet ψ₀ k) ∧
        -- K on the image of the finite jet map. Only the output modulo
        -- normal order N+1 is used, and it is independent of extension.
        ∃ applyK : (∀ k : ℕ, k ≤ N → Jet k) → (Fin 3 → ℂ) → ℂ,
          (∀ φ, IsNegMasslessOn g E ρ φ →
            e1LineNormalVanishesOn (N + 1) ann
              (fun z => applyK (fun k _ => fieldJet φ k) z -
                e1PenroseInverse g E A.φ Γ φ z)) ∧
          (∀ j, Solves j → e1LineNormalVanishesOn (N + 1) ann
              (fun z => applyK j z - A.β false true z)) ∧
          ∀ φ, IsNegMasslessOn g E ρ φ → (∀ k ≤ N, negMasslessFreeRecord φ k = u k) →
            (∀ k ≤ N, fieldJet φ k = fieldJet ψ₀ k) ∧
            e1LineNormalVanishesOn (N + 1) ann
              (fun z => e1PenroseInverse g E A.φ Γ φ z - A.β false true z)
  ∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k),
    IsGenerationInput a → IsBoundedGenerationInput a →
    ∃ e : GenerationParam (k + 1) ≃L[ℂ] (GenerationParam k × ℂ),
      let b := scaledNegativeInputV1 a e
      IsGenerationInput b ∧ IsBoundedGenerationInput b ∧
      (∀ p ∈ a.base, ∀ t ∈ ball (0 : ℂ) 2,
        e.symm (p,t) ∈ b.base ∧ b.label (e.symm (p,t)) = a.label p ∧
        generationPlus (b.input (e.symm (p,t))) = generationPlus (a.input p) ∧
        generationMinus (b.input (e.symm (p,t))) = fun r => t • generationMinus (a.input p) r) ∧
      (∃ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc) ∧
      ∀ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc →
      ∀ Tc : ℝ, 1 ≤ Tc → Tc < Wc.Tb →
        let W := a.base ×ˢ ball (0 : ℂ) Wc.Tb
        let K := a.retained ×ˢ closedBall (0 : ℂ) Tc
        let Λ := fun q : GenerationParam k × ℂ => q.2 * a.label q.1
        let g := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.metric (e.symm (q.1,t)) q.2
        let E := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.frame (e.symm (q.1,t)) q.2
        let ψ := fun q => linearizedNegWeyl (Λ q) (g q) (E q)
        (∀ q ∈ W, ∀ t ∈ ball (0 : ℂ) 2,
          IsMarkedNormalEinsteinOn (Λ q) (g q t) Wc.radius ∧
          IsRadialFrameOn (g q t) Wc.radius (E q t) ∧
          germPlusRecord (Λ q) (g q t) = (fun r => q.2 • generationPlus (a.input q.1) r) ∧
          germMinusRecord (Λ q) (g q t) = fun r => t • q.2 • generationMinus (a.input q.1) r) ∧
        (∀ B, AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) Wc.radius)) ∧
        (∀ q ∈ W,
          (∀ x ∈ ball (0 : Point) Wc.radius, ∀ A B C D : SpinIndex,
            negativeWeylSpinor (Λ q) (g q 0) (E q 0) x A B C D = 0) ∧
          IsNegMasslessOn (g q 0) (E q 0) Wc.radius (ψ q) ∧
          negMasslessFreeRecord (ψ q) = fun r => q.2 • generationMinus (a.input q.1) r) ∧
        ∃ Z : GenerationParam k × ℂ → OrdinaryTuple Bool,
          HasEinsteinRegistrationFamilyV1 W K Λ (fun q => g q 0) Wc.radius (fun q => E q 0) ψ Z ∧
          (∃ I : Set (GenerationParam k × ℂ), IsOpen I ∧ K ⊆ I ∧ I ⊆ W ∧
            ∀ q ∈ I, Realizes (g q 0) (E q 0) Wc.radius (Z q) (ψ q)
              (fun r => q.2 • generationMinus (a.input q.1) r)) ∧
          (∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ a : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 → (Z q).κ a z a = 1) ∧
          ∃ (J : Set (GenerationParam k)) (O : Set (Fin 3 → ℂ)),
            IsOpen J ∧ a.retained ⊆ J ∧ J ⊆ a.base ∧
            IsOpen O ∧ (∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
            AnalyticOnNhd ℂ (fun q : GenerationParam k × (Fin 3 → ℂ) => (Z (q.1,1)).β false true q.2)
              (J ×ˢ O) ∧
            (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O →
              ∃ L : ℝ, ∀ p ∈ a.retained, ∀ z ∈ C, ‖(Z (p,1)).β false true z‖ ≤ L) ∧
            ∀ p ∈ J,
              let A := Z (p,1)
              O ⊆ A.O false true ∧
              IsOrdinaryTuple (a.label p) A ∧
              IsOrdinaryRegisteredObj (a.label p) (a.input p) A ∧
              IsOriginalInput (ordinaryTupleDecodeInput (a.label p) A) ∧
              generationPlus (ordinaryTupleDecodeInput (a.label p) A) = generationPlus (a.input p) ∧
              generationMinus (ordinaryTupleDecodeInput (a.label p) A) = generationMinus (a.input p) ∧
              OriginalInputEquiv (ordinaryTupleDecodeInput (a.label p) A) (a.input p) ∧
              OriginalInputEquiv (a.input p) (ordinaryTupleDecodeInput (a.label p) A) ∧
              OrdinaryTupleComparable A (ordinaryRegister (a.label p) (a.input p)) ∧
              OrdinaryTupleComparable (ordinaryRegister (a.label p) (a.input p)) A

end ProjectiveTwistorEinsteinGerms.Cards

end
