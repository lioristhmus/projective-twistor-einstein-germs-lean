module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_scaled_negative_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- For any fixed presentation and an independently given ordinary family,
decode on a common base before re-registering. The *same* zero-slice
family provides the local forms and the contour. On its unit slice
the resulting objects are comparable in both directions to the
original ordinary representatives. The same field is read on their actual
incidence by a common holomorphic splitting. It agrees with the generated
field on a common ball, for each admitted normalization. -/
def T_7_4_joint_ordinary_comparison_v4 : Prop :=
  ∀ (P : GenerationPresentation) {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W₀ : GenerationParam k → OrdinaryTuple ι),
    IsOrdinaryRepresentativeFamilyV4 Ω W₀ →
    ∀ K : Set (GenerationParam k), IsCompact K → K.Nonempty → K ⊆ Ω →
    ∃ (a : GenerationInput k) (r s : ℝ) (g : GenerationParam k → MetricField)
      (ψ₀ : GenerationParam k → Point → (Fin 4 → SpinIndex) → ℂ),
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧ a.retained = K ∧
      closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < r ∧ 0 < s ∧
      AnalyticOnNhd ℂ a.label a.base ∧
      (∀ i j, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => g y.1 y.2 i j)
        (a.base ×ˢ ball (0 : MPt) r)) ∧
      (∀ i, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => ψ₀ y.1 y.2 i)
        (a.base ×ˢ ball (0 : MPt) s)) ∧
      IsResidueHoloPlusFamily k a.base (fun p => generationPlus (a.input p)) ∧
      IsResidueHoloMinusFamily k a.base (fun p => generationMinus (a.input p)) ∧
      (∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n
        (generationPlus (a.input p) n) b j) a.base ∧
        AnalyticOnNhd ℂ (fun p => residueMinusComp n
        (generationMinus (a.input p) n) b j) a.base) ∧
      (∀ p ∈ a.base, let Z := W₀ p
        let d := ordinaryTupleDecodeInput (a.label p) Z
        IsOrdinaryTuple (a.label p) Z ∧
        IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ (g p) ∧
        a.label p = markScalarCurvature (g p) / 4 ∧
        IsMarkedEinsteinGerm (a.label p) (g p) ∧
        (a.input p).1.2.2 = d.1.2.2 ∧ (a.input p).2.2.2 = d.2.2.2 ∧
        OriginalInputEquiv (a.input p) d ∧ OriginalInputEquiv d (a.input p) ∧
        generationPlus (a.input p) = germPlusRecord (a.label p) (g p) ∧
        generationMinus (a.input p) = negMasslessFreeRecord (ψ₀ p) ∧
        ∀ {τ : Type} (A : OrdinaryTuple τ), IsOrdinaryTuple (a.label p) A →
          OriginalInputEquiv (ordinaryTupleDecodeInput (a.label p) A) (a.input p) →
          OrdinaryTupleComparable A Z ∧ OrdinaryTupleComparable Z A) ∧
      (∀ p ∈ a.base, ∃ (χ : GenerationParam k × MPt → MPt)
        (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
        (l : GenerationParam k → MPt → Bool → ℂ → ι → ℂ),
        AnalyticAt ℂ χ (p,0) ∧ (∀ i j, AnalyticAt ℂ (fun t => B t i j) (p,0)) ∧
        (∀ᶠ q in 𝓝 p,
          χ (q,0) = 0 ∧ B (q,0) = 1 ∧
          ∀ᶠ x in 𝓝 (0 : MPt),
            IsLineEmbedding (W₀ q).O (W₀ q).φ ((W₀ q).ℓ (χ (q,x))) ∧
            IsLineCentralCalibration (W₀ q).O (W₀ q).φ (W₀ q).lam (W₀ q).τ ((W₀ q).ℓ (χ (q,x))) (l q x)) ∧
      let L := fun (a : Bool) (t : GenerationParam k × MPt) (z : ℂ) =>
        (W₀ t.1).ℓ (χ t) a (spinMobius (B t) a z)
      let K := fun (a : Bool) (i : ι) (t : GenerationParam k × MPt) (z : ℂ) =>
        spinMobiusMult (B t) a z * l t.1 t.2 a (spinMobius (B t) a z) i
      let C := fun a i j (t : GenerationParam k × MPt) z =>
        (K a i t z)⁻¹ ^ 6 * (W₀ t.1).β i j (atlasCoord (W₀ t.1).φ (L a t z) i)
      ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
        (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
        (V : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
        0 < r ∧ (∀ a i, IsOpen (V a i) ∧
          ∀ u ∈ V a i, AtlasInChart (W₀ u.1.1).O (L a u.1 u.2) i) ∧
        (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ V a i) ∧
        DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
        (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) ∧
        (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
          (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
            C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
          ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
            ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
            C false i j (q,x) z - F ((q,x),z) =
              z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z)) ∧
        ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
          ψ₀ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) ∧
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
            (∃ (J : Set (GenerationParam k)) (O : Set (Fin 3 → ℂ)),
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
                OrdinaryTupleComparable (ordinaryRegister (a.label p) (a.input p)) A ∧
                OrdinaryTupleComparable A (W₀ p) ∧ OrdinaryTupleComparable (W₀ p) A ∧
                ∀ x ∈ ball (0 : Point) (min s Wc.radius), ψ₀ p x = ψ (p,1) x) ∧
            ∃ (I : Set (GenerationParam k × ℂ)) (U : Bool → Set (Fin 3 → ℂ)) (O : Set (Fin 3 → ℂ)),
              IsOpen I ∧ K ⊆ I ∧ I ⊆ W ∧ (∀ a, IsOpen (U a)) ∧ IsOpen O ∧
              (∀ a : Bool, ∀ ζ ∈ closedBall (0 : ℂ) (11 / 10 : ℝ), (![0,0,ζ] : Fin 3 → ℂ) ∈ U a) ∧
              (∀ ζ : ℂ, (5/4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5/4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
              (∀ p ∈ I, (∀ a, U a ⊆ (Z p).U a) ∧ O ⊆ (Z p).O false true ∧
                ∀ z ∈ O, (Z p).φ false true z ∈ U true) ∧
              AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).φ false true q.2) (I ×ˢ O) ∧
              AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).lam false true q.2) (I ×ˢ O) ∧
              AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).β false true q.2) (I ×ˢ O) ∧
              ∀ a : Bool,
                (∀ p ∈ I, ∀ z ∈ U a,
                  (∀ j : Fin 3, (Z p).τ a z (Pi.single j 1) =
                    alphaThetaForm (g p 0) (E p 0) a (alphaSection a z) (alphaSectionVec a j)) ∧
                  (Z p).aK a z = (if a then (1 : ℂ) else -1) * ((E p 0 (alphaSection a z).1)⁻¹).det *
                    (alphaFreeMinor (E p 0) a (alphaSection a z)).det) ∧
                (∀ j : Fin 3, AnalyticOnNhd ℂ
                  (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).τ a q.2 (Pi.single j 1)) (I ×ˢ U a)) ∧
                AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).aK a q.2) (I ×ˢ U a)

end ProjectiveTwistorEinsteinGerms.Cards
end
