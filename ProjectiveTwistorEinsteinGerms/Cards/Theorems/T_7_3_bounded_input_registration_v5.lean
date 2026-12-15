module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_scaled_negative_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology
open Filter
open FixedTangent PlaneWaves CoordinateFields Metric

/-- Proposition 7.3 on bounded original inputs. There is one bounded
family with negative record t U⁻. Work with any Cartan witness of the
given presentation on that family. The quotient and representative
come from its zero-t slice. Both comparisons at unit amplitude use
the restriction of this very same representative. The same root is normalized to one on both closed angular unit discs throughout a neighbourhood of the retained set. -/
def T_7_3_bounded_input_registration_v5 : Prop :=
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
