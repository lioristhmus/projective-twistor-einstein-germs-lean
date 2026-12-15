module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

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

/-- For every independently admitted ordinary family, the retained
parameters have actual atlas comparisons given by the joint incidence maps.
In each visible chart the lift and cochain agree as germs with the joint
representatives, also after composition with the local inverse.
On these same choices all finite joint jets respect inversion, calibration
(at each fixed direction), the root power, the form and both coboundary
identities. The comparisons concern Taylor restrictions of analytic families. -/
def T_7_4_joint_ordinary_atlas_jets_v5 : Prop :=
  ∀ (P : GenerationPresentation) {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W₀ : GenerationParam k → OrdinaryTuple ι),
    IsOrdinaryRepresentativeFamilyV4 Ω W₀ →
    ∀ K : Set (GenerationParam k), IsCompact K → K.Nonempty → K ⊆ Ω →
    ∃ (a : GenerationInput k) (r s : ℝ) (g₀ : GenerationParam k → MetricField)
      (ψ₀ : GenerationParam k → Point → (Fin 4 → SpinIndex) → ℂ),
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧ a.retained = K ∧
      closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < r ∧ 0 < s ∧
      AnalyticOnNhd ℂ a.label a.base ∧
      (∀ i j, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => g₀ y.1 y.2 i j)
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
        IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ (g₀ p) ∧
        a.label p = markScalarCurvature (g₀ p) / 4 ∧
        IsMarkedEinsteinGerm (a.label p) (g₀ p) ∧
        (a.input p).1.2.2 = d.1.2.2 ∧ (a.input p).2.2.2 = d.2.2.2 ∧
        OriginalInputEquiv (a.input p) d ∧ OriginalInputEquiv d (a.input p) ∧
        generationPlus (a.input p) = germPlusRecord (a.label p) (g₀ p) ∧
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
            (∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ a : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 → (Z q).κ a z a = 1) ∧
            (∃ (J : Set (GenerationParam k)) (O : Set (Fin 3 → ℂ)),
              IsOpen J ∧ a.retained ⊆ J ∧ J ⊆ a.base ∧
              IsOpen O ∧ (∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
              AnalyticOnNhd ℂ (fun q : GenerationParam k × (Fin 3 → ℂ) => (Z (q.1,1)).β false true q.2)
                (J ×ˢ O) ∧
              (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O →
                ∃ L : ℝ, ∀ p ∈ a.retained, ∀ z ∈ C, ‖(Z (p,1)).β false true z‖ ≤ L) ∧
              ∃ (rX : ℝ) (χ : GenerationParam k × MPt → MPt),
              0 < rX ∧ AnalyticOnNhd ℂ χ (J ×ˢ ball (0 : MPt) rX) ∧
              (∃ M : ℝ, ∀ p ∈ a.retained, ∀ x ∈ closedBall (0 : MPt) (rX/2), ‖χ (p,x)‖ ≤ M) ∧
              (∃ (R₀ r₁ ε : ℝ)
                  (H : GenerationParam k → Bool → Point × ℂ → (Fin 3 → ℂ))
                  (Γ : GenerationParam k → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
                0 < ε ∧ (∀ p ∈ J, let A := Z (p,1)
                  A.ℓ = e1QuotientSkyLine (H p) ∧
                  A.lam = e1TwoChartBundleTrans (g (p,1) 0) (E (p,1) 0) A.φ (Γ p) ∧
                  IsNormalizedQuotientOrdinary (a.label p) (g (p,1) 0) Wc.radius (E (p,1) 0)
                    R₀ r₁ ε A.U A.O A.φ (H p) (Γ p) A.aK A.τ A.β A.κ) ∧
                (∀ p ∈ J, ∀ a, ∀ z : ℂ, ‖z‖ ≤ 1 →
                  AnalyticAt ℂ (fun u : (GenerationParam k × MPt) × ℂ =>
                    H u.1.1 a (u.1.2,u.2)) ((p,0),z)) ∧
                let G := fun u : (GenerationParam k × MPt) × ℂ =>
                  let q := (u.1.1,(1:ℂ))
                  e1QuotientPullback (g q 0) (E q 0) (H u.1.1) (Γ u.1.1) ((Z q).β false true) (u.1.2,u.2)
                AnalyticOnNhd ℂ G ((J ×ˢ ball (0 : MPt) ε) ×ˢ
                  {z : ℂ | (5/4 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 5/4}) ∧
                (∀ p ∈ J, ∀ (r₀ : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ),
                  0 < r₀ →
                  DifferentiableOn ℂ F (ball (p,(0 : MPt)) r₀ ×ˢ
                    {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) →
                  (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
                    ψ₀ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) →
                  ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₀ ∧ δ ≤ ε ∧ ball p δ ⊆ J ∧
                    let Q := ball p δ ×ˢ ball (0 : MPt) δ
                    let D := Q ×ˢ ball (0 : ℂ) (6/5)
                    ∃ v : Bool → (GenerationParam k × MPt) × ℂ → ℂ,
                      (∀ a, AnalyticOnNhd ℂ (v a) D) ∧
                      (∀ C, IsCompact C → C ⊆ D → ∃ M : ℝ, ∀ t ∈ C, ∀ a, ‖v a t‖ ≤ M) ∧
                      (∀ t ∈ Q, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
                        G (t,z) - F (t,z) = z ^ (-6 : ℤ) * v true (t,z⁻¹) - v false (t,z)) ∧
                      (∀ a (b : (GenerationParam k × MPt) × ℂ → ℂ) (V : Set ((GenerationParam k × MPt) × ℂ)),
                        IsOpen V → DifferentiableOn ℂ b V →
                        let hit := fun u : GenerationParam k × (Fin 3 → ℂ) =>
                          ((u.1,(e1AlphaSection a u.2).1),(e1AlphaSection a u.2).2)
                        let U := (ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)) ∩ hit ⁻¹' V
                        AnalyticOnNhd ℂ (fun u => v a (hit u) - b (hit u)) U ∧
                        ∀ C, IsCompact C → C ⊆ U → ∃ M : ℝ, ∀ u ∈ C, ‖v a (hit u) - b (hit u)‖ ≤ M) ∧
                      (∀ t ∈ Q, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
                        ∀ c bN bS : ℂ, c - F (t,z) = z ^ (-6 : ℤ) * bS - bN →
                          G (t,z) - c = z ^ (-6 : ℤ) * (v true (t,z⁻¹) - bS) - (v false (t,z) - bN)) ∧
                      ∀ a, let hit := fun u : GenerationParam k × (Fin 3 → ℂ) =>
                        ((u.1,(e1AlphaSection a u.2).1),(e1AlphaSection a u.2).2)
                      let U := ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)
                      AnalyticOnNhd ℂ (fun u => v a (hit u)) U ∧
                      ∀ C, IsCompact C → C ⊆ U → ∃ M : ℝ, ∀ u ∈ C, ‖v a (hit u)‖ ≤ M) ∧
                ∀ p ∈ a.retained,
                  let W := W₀
                  let Z := fun q : GenerationParam k => Z (q,1)
                  let U := J
                  let ψ := ψ₀
                  ∃ (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
                      (l : GenerationParam k → MPt → Bool → ℂ → ι → ℂ),
                      AnalyticAt ℂ χ (p,0) ∧ (∀ i j, AnalyticAt ℂ (fun t => B t i j) (p,0)) ∧
                      (∀ᶠ q in 𝓝 p,
                        χ (q,0) = 0 ∧ B (q,0) = 1 ∧
                        ∀ᶠ x in 𝓝 (0 : MPt),
                          IsLineEmbedding (W q).O (W q).φ ((W q).ℓ (χ (q,x))) ∧
                          IsLineCentralCalibration (W q).O (W q).φ (W q).lam (W q).τ ((W q).ℓ (χ (q,x))) (l q x)) ∧
                    let L := fun (a : Bool) (t : GenerationParam k × MPt) (z : ℂ) =>
                      (W t.1).ℓ (χ t) a (spinMobius (B t) a z)
                    let K := fun (a : Bool) (i : ι) (t : GenerationParam k × MPt) (z : ℂ) =>
                      spinMobiusMult (B t) a z * l t.1 t.2 a (spinMobius (B t) a z) i
                    let C := fun a i j (t : GenerationParam k × MPt) z =>
                      (K a i t z)⁻¹ ^ 6 * (W t.1).β i j (atlasCoord (W t.1).φ (L a t z) i)
                    ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
                      (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
                      (V : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
                      0 < r ∧ (∀ a i, IsOpen (V a i) ∧
                        ∀ u ∈ V a i, AtlasInChart (W u.1.1).O (L a u.1 u.2) i) ∧
                      (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ V a i) ∧
                      DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
                      (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) ∧
                      ∃ R : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ,
                      (∀ a i, AnalyticOnNhd ℂ
                          (fun u : (GenerationParam k × MPt) × ℂ => atlasCoord (W u.1.1).φ (L a u.1 u.2) i)
                            (V a i) ∧ AnalyticOnNhd ℂ (R a i) (V a i)) ∧
                      (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ a i z, ((q,x),z) ∈ V a i →
                        R a i ((q,x),z) = (K a i (q,x) z)⁻¹ ^ 6) ∧
                      (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
                        (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
                          C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
                        ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
                          ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
                          C false i j (q,x) z - F ((q,x),z) =
                            z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z)) ∧
                      (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
                        ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) ∧
                      let hit := fun (a : Bool) (q : GenerationParam k) (y : Fin 3 → ℂ) =>
                        ((q,(e1AlphaSection a y).1),(e1AlphaSection a y).2)
                      let Y := fun (a : Bool) q y => L a (hit a q y).1 (hit a q y).2
                      let Yc := fun (a : Bool) i q y => atlasCoord (W q).φ (Y a q y) i
                      ∃ (δ : ℝ) (v : Bool → (GenerationParam k × MPt) × ℂ → ℂ),
                        0 < δ ∧ ball p δ ⊆ U ∧
                        (∀ a, AnalyticOnNhd ℂ (v a) ((ball p δ ×ˢ ball (0 : MPt) δ) ×ˢ ball (0 : ℂ) (6/5))) ∧
                        (∀ t ∈ ball p δ ×ˢ ball (0 : MPt) δ, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
                          G (t,z) - F (t,z) = z ^ (-6 : ℤ) * v true (t,z⁻¹) - v false (t,z)) ∧
                        let D := fun a i => (ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)) ∩
                          (fun u : GenerationParam k × (Fin 3 → ℂ) => hit a u.1 u.2) ⁻¹' V a i
                        let d := fun a i (u : GenerationParam k × (Fin 3 → ℂ)) =>
                          v a (hit a u.1 u.2) - b a i (hit a u.1 u.2)
                        (∀ a i, IsOpen (D a i) ∧
                          AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2) (D a i) ∧
                          AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => R a i (hit a u.1 u.2)) (D a i) ∧
                          AnalyticOnNhd ℂ (d a i) (D a i) ∧
                          ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ u ∈ C, ‖d a i u‖ ≤ M) ∧
                        (∀ a, ∀ u ∈ ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ), ∃ i, u ∈ D a i) ∧
                        let N := fun a i q y => (K a i (hit a q y).1 (hit a q y).2)⁻¹
                        ∃ Λ : Bool → ι → ℂ → GenerationParam k × (Fin 3 → ℂ) → ℂ,
                        (∀ a i z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i →
                          ∀ᶠ u in 𝓝 ((p,(0 : MPt)),z), ‖u.2‖ ≤ (1 : ℝ) →
                            let y := H u.1.1 a (u.1.2,u.2)
                            u ∈ V a i ∧ (u.1.1,y) ∈ D a i ∧
                            atlasCoord (W u.1.1).φ (L a u.1 u.2) i = Yc a i u.1.1 y) ∧
                        (∀ a i z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i →
                          let φ := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2
                          let f := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,φ u)
                          let y := (![0,0,z] : Fin 3 → ℂ)
                          let ρ₀ := Λ a i z
                          (∀ᶠ t in 𝓝 (p,z), ‖t.2‖ ≤ (1 : ℝ) →
                            let w := (![0,0,t.2] : Fin 3 → ℂ)
                            Y a t.1 w = (W t.1).ℓ 0 a t.2 ∧
                            (Z t.1).κ a t.2 a = ρ₀ (t.1,w) * (W t.1).κ a t.2 i) ∧
                          (∀ᶠ q in 𝓝 p, ∀ᶠ w in 𝓝 y, ρ₀ (q,w) = N a i q w) ∧
                          ∃ (I : GenerationParam k × (Fin 3 → ℂ) → (Fin 3 → ℂ))
                            (P Q : Set (GenerationParam k × (Fin 3 → ℂ))),
                            let f' := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,I u)
                            IsOpen P ∧ (p,y) ∈ P ∧ IsOpen Q ∧ f (p,y) ∈ Q ∧
                            MapsTo f P Q ∧ MapsTo f' Q P ∧ LeftInvOn f' f P ∧ RightInvOn f' f Q ∧
                            AnalyticOnNhd ℂ φ P ∧ AnalyticOnNhd ℂ ρ₀ P ∧ AnalyticOnNhd ℂ (d a i) P ∧
                            AnalyticOnNhd ℂ I Q ∧ AnalyticOnNhd ℂ (fun u => (ρ₀ (f' u))⁻¹) Q ∧
                            AnalyticOnNhd ℂ (fun u => (ρ₀ (f' u))⁻¹ ^ 6 * d a i (f' u)) Q ∧
                            (∀ n : ℕ,
                              let σ := fun u => (ρ₀ (f' u))⁻¹
                              let d' := fun u => σ u ^ 6 * d a i (f' u)
                              (∀ u ∈ P, h5JetEq n u (f' ∘ f) id ∧
                                h5JetEq n u (fun t => σ (f t) * ρ₀ t) (fun _ => 1) ∧
                                h5JetEq n u (fun t => ρ₀ t ^ 6) (fun t => R a i (hit a t.1 t.2)) ∧
                                h5JetEq n u (d' ∘ f) (fun t => (ρ₀ t)⁻¹ ^ 6 * d a i t)) ∧
                              (∀ u ∈ Q, h5JetEq n u (f ∘ f') id ∧
                                h5JetEq n u (fun t => ρ₀ (f' t) * σ t) (fun _ => 1) ∧
                                h5JetEq n u (fun t => ρ₀ (f' t) ^ 6 * d' t) (d a i ∘ f')) ∧
                              h5JetEq n p (fun q => (Z q).κ a z a)
                                (fun q => ρ₀ (q,y) * (W q).κ a z i) ∧
                              h5JetEq n (p,y)
                                (fun t => (W t.1).aK i (φ t) * (transJac (Yc a i t.1) t.2).det)
                                (fun t => ρ₀ t ^ 4 * (Z t.1).aK a t.2) ∧
                              ∀ j : Fin 3, h5JetEq n (p,y)
                                (fun t => (W t.1).τ i (φ t) (fderiv ℂ (Yc a i t.1) t.2 (Pi.single j 1)))
                                (fun t => ρ₀ t ^ 2 * (Z t.1).τ a t.2 (Pi.single j 1))) ∧
                            ∀ u ∈ P, u ∈ D a i ∧ u.2 ∈ (Z u.1).U a ∧ φ u ∈ (W u.1).U i ∧
                              ρ₀ u ≠ 0 ∧ ρ₀ u ^ 6 = R a i (hit a u.1 u.2) ∧
                              (W u.1).aK i (φ u) * (transJac (Yc a i u.1) u.2).det = ρ₀ u ^ 4 * (Z u.1).aK a u.2 ∧
                              ∀ w, (W u.1).τ i (φ u) (fderiv ℂ (Yc a i u.1) u.2 w) =
                                ρ₀ u ^ 2 * (Z u.1).τ a u.2 w) ∧
                        (∀ a i j z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i → (p,![0,0,z]) ∈ D a j →
                          ∀ᶠ u in 𝓝 ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ)),
                            let q := u.1
                            let y := u.2
                            let ρ₀ := Λ a i z u
                            let ρ₁ := Λ a j z u
                            u ∈ D a i ∧ u ∈ D a j ∧ Yc a i q y ∈ (W q).O i j ∧
                            (W q).φ i j (Yc a i q y) = Yc a j q y ∧
                            ρ₁ = (W q).lam i j (Yc a i q y) * ρ₀ ∧
                            0 - ρ₀ ^ 6 * (W q).β i j (Yc a i q y) = d a j u - d a i u ∧
                            0 - (W q).β i j (Yc a i q y) = (W q).lam i j (Yc a i q y) ^ 6 *
                              (ρ₁⁻¹ ^ 6 * d a j u) - ρ₀⁻¹ ^ 6 * d a i u) ∧
                        (∀ z : ℂ, ‖z‖ = 1 →
                          ∀ i j, (p,![0,0,z]) ∈ D false i → (p,![0,0,z⁻¹]) ∈ D true j →
                            ∀ᶠ u in 𝓝 ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ)),
                            let q := u.1
                            let y := u.2
                            let y' := (Z q).φ false true y
                            q ∈ U ∧ y ∈ (Z q).O false true ∧
                            (q,y) ∈ D false i ∧ (q,y') ∈ D true j ∧
                            Yc false i q y ∈ (W q).O i j ∧
                            (W q).φ i j (Yc false i q y) = Yc true j q y' ∧
                            let ρ₀ := Λ false i z u
                            let ρ₁ := Λ true j z⁻¹ (q,y')
                            ρ₁ * (Z q).lam false true y = (W q).lam i j (Yc false i q y) * ρ₀ ∧
                            (Z q).β false true y - ρ₀ ^ 6 * (W q).β i j (Yc false i q y) =
                              (Z q).lam false true y ^ 6 * d true j (q,y') - d false i u ∧
                            ρ₀⁻¹ ^ 6 * (Z q).β false true y - (W q).β i j (Yc false i q y) =
                              (W q).lam i j (Yc false i q y) ^ 6 * (ρ₁⁻¹ ^ 6 * d true j (q,y')) -
                                ρ₀⁻¹ ^ 6 * d false i u) ∧
                        (∀ a i j z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i → (p,![0,0,z]) ∈ D a j →
                          ∀ n : ℕ,
                            let t := ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ))
                            let h := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2
                            let μ := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).lam i j (h u)
                            let β := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).β i j (h u)
                            let ρ := Λ a i z
                            let σ := Λ a j z
                            h5JetEq n t (fun u => (W u.1).φ i j (h u)) (fun u => Yc a j u.1 u.2) ∧
                            h5JetEq n t σ (fun u => μ u * ρ u) ∧
                            h5JetEq n t (fun u => 0 - ρ u ^ 6 * β u) (fun u => d a j u - d a i u) ∧
                            h5JetEq n t (fun u => 0 - β u)
                              (fun u => μ u ^ 6 * ((σ u)⁻¹ ^ 6 * d a j u) - (ρ u)⁻¹ ^ 6 * d a i u)) ∧
                        (∀ z : ℂ, ‖z‖ = 1 →
                          ∀ i j, (p,![0,0,z]) ∈ D false i → (p,![0,0,z⁻¹]) ∈ D true j →
                          ∀ n : ℕ,
                            let t := ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ))
                            let h := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc false i u.1 u.2
                            let e := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,(Z u.1).φ false true u.2)
                            let μ := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).lam i j (h u)
                            let β := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).β i j (h u)
                            let lam₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).lam false true u.2
                            let β₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).β false true u.2
                            let ρ := Λ false i z
                            let σ := Λ true j z⁻¹
                            h5JetEq n t (fun u => (W u.1).φ i j (h u)) (fun u => Yc true j u.1 (e u).2) ∧
                            h5JetEq n t (fun u => σ (e u) * lam₀ u) (fun u => μ u * ρ u) ∧
                            h5JetEq n t (fun u => β₀ u - ρ u ^ 6 * β u)
                              (fun u => lam₀ u ^ 6 * d true j (e u) - d false i u) ∧
                            h5JetEq n t (fun u => (ρ u)⁻¹ ^ 6 * β₀ u - β u)
                              (fun u => μ u ^ 6 * ((σ (e u))⁻¹ ^ 6 * d true j (e u)) -
                                (ρ u)⁻¹ ^ 6 * d false i u)) ∧
                        let A := Z p
                        let Z₀ := W p
                        let X := fun x => χ (p,x)
                        let Ys := fun a => Y a p
                        let Ds := fun a i => {y | (p,y) ∈ D a i}
                        let Ns := fun a i => N a i p
                        let ds := fun a i y => d a i (p,y)
                        let ρ := fun a i z y => Λ a i z (p,y)
                        let c := fun z : ℂ => (![0,0,z] : Fin 3 → ℂ)
                        let f := fun t : Bool × (Fin 3 → ℂ) => Ys t.1 t.2
                        ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
                          (f' : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
                          (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
                          (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ Ds a i →
                            (∀ᶠ y in 𝓝 (c z), y ∈ V a ∧ L a i y = Ns a i y ∧ v a i y = ds a i y ∧
                              L a i y = ρ a i z y) ∧
                            let w₀ := atlasCoord Z₀.φ (Ys a (c z)) i
                            ∀ I : (Fin 3 → ℂ) → (Fin 3 → ℂ), ContinuousAt I w₀ → I w₀ = c z →
                              (∀ᶠ w in 𝓝 w₀, atlasCoord Z₀.φ (Ys a (I w)) i = w) →
                              ∀ᶠ w in 𝓝 w₀, w ∈ V' i ∧ AtlasSame A.O A.φ (f' (i,w)) (a,I w) ∧
                                L a i (I w) = Ns a i (I w) ∧ v a i (I w) = ds a i (I w) ∧
                                (L a i (I w))⁻¹ = (ρ a i z (I w))⁻¹ ∧
                                (L a i (I w))⁻¹ ^ 6 * v a i (I w) =
                                  (ρ a i z (I w))⁻¹ ^ 6 * ds a i (I w)) ∧
                          IsAtlasNbhd A.U A.O A.φ V {p | ∃ a ζ, p = A.ℓ 0 a ζ} ∧
                          IsAtlasNbhd Z₀.U Z₀.O Z₀.φ V' {q | ∃ a ζ, q = Z₀.ℓ 0 a ζ} ∧
                          IsAtlasMapOn A.O A.φ Z₀.O Z₀.φ V f ∧ IsAtlasMapOn Z₀.O Z₀.φ A.O A.φ V' f' ∧
                          (∀ y z, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z → AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y) ∧
                          (∀ y z, AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y → AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z) ∧
                          (∀ᶠ x in 𝓝 (0 : MPt), ∃ d : Bool → ℂ → Bool × ℂ, ∀ a ζ,
                            AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ x a ζ) (Z₀.ℓ (X x) (d a ζ).1 (d a ζ).2)) ∧
                          (∀ a ζ, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ 0 a ζ) (Z₀.ℓ 0 a ζ)) ∧
                          let D := fun a i => {y | y ∈ V a ∧ AtlasInChart Z₀.O (f (a,y)) i}
                          let F := fun a i y => atlasCoord Z₀.φ (f (a,y)) i
                          (∀ a i, IsOpen (D a i) ∧ AnalyticOnNhd ℂ (F a i) (D a i) ∧
                            AnalyticOnNhd ℂ (L a i) (D a i) ∧ AnalyticOnNhd ℂ (v a i) (D a i) ∧
                            AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) ∧
                            ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ y ∈ C,
                              ‖v a i y‖ ≤ M ∧ ‖(L a i y)⁻¹ ^ 6 * v a i y‖ ≤ M) ∧
                          (∀ a b i j y z, y ∈ D a i → z ∈ D b j → AtlasSame A.O A.φ (a,y) (b,z) →
                            L b j z * A.lam a b y = Z₀.lam i j (F a i y) * L a i y) ∧
                          (∀ a i, ∀ y ∈ D a i, L a i y ≠ 0 ∧
                            Z₀.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * A.aK a y ∧
                            ∀ w, Z₀.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * A.τ a y w) ∧
                          (∀ c ζ a i, AtlasInChart A.O (A.ℓ 0 c ζ) a →
                            atlasCoord A.φ (A.ℓ 0 c ζ) a ∈ D a i → AtlasInChart Z₀.O (Z₀.ℓ 0 c ζ) i →
                            A.κ c ζ a = L a i (atlasCoord A.φ (A.ℓ 0 c ζ) a) * Z₀.κ c ζ i) ∧
                          ∀ a b i j y, y ∈ A.O a b → y ∈ D a i → A.φ a b y ∈ D b j →
                            let z := A.φ a b y
                            A.β a b y - L a i y ^ 6 * Z₀.β i j (F a i y) =
                              A.lam a b y ^ 6 * v b j z - v a i y ∧
                            (L a i y)⁻¹ ^ 6 * A.β a b y - Z₀.β i j (F a i y) =
                              Z₀.lam i j (F a i y) ^ 6 * ((L b j z)⁻¹ ^ 6 * v b j z) -
                                (L a i y)⁻¹ ^ 6 * v a i y) ∧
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
                (∀ x ∈ ball (0 : Point) (min s Wc.radius), ψ₀ p x = ψ (p,1) x) ∧
                let X := fun x => χ (p,x)
                let Z₀ := W₀ p
                IsFixedMarkIsometryVia X (g (p,1) 0) (g₀ p) ∧
                ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
                  (f : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)) (f' : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
                  (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
                  IsAtlasNbhd A.U A.O A.φ V {p | ∃ a ζ, p = A.ℓ 0 a ζ} ∧
                  IsAtlasNbhd Z₀.U Z₀.O Z₀.φ V' {q | ∃ a ζ, q = Z₀.ℓ 0 a ζ} ∧
                  IsAtlasMapOn A.O A.φ Z₀.O Z₀.φ V f ∧ IsAtlasMapOn Z₀.O Z₀.φ A.O A.φ V' f' ∧
                  (∀ y z, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z → AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y) ∧
                  (∀ y z, AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y → AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z) ∧
                  (∀ᶠ x in 𝓝 (0 : MPt), ∃ d : Bool → ℂ → Bool × ℂ, ∀ a ζ,
                    AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ x a ζ) (Z₀.ℓ (X x) (d a ζ).1 (d a ζ).2)) ∧
                  (∀ a ζ, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ 0 a ζ) (Z₀.ℓ 0 a ζ)) ∧
                  let D := fun a i => {y | y ∈ V a ∧ AtlasInChart Z₀.O (f (a,y)) i}
                  let F := fun a i y => atlasCoord Z₀.φ (f (a,y)) i
                  (∀ a i, IsOpen (D a i) ∧ AnalyticOnNhd ℂ (F a i) (D a i) ∧
                    AnalyticOnNhd ℂ (L a i) (D a i) ∧ AnalyticOnNhd ℂ (v a i) (D a i) ∧
                    AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) ∧
                    ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ y ∈ C,
                      ‖v a i y‖ ≤ M ∧ ‖(L a i y)⁻¹ ^ 6 * v a i y‖ ≤ M) ∧
                  (∀ a b i j y z, y ∈ D a i → z ∈ D b j → AtlasSame A.O A.φ (a,y) (b,z) →
                    L b j z * A.lam a b y = Z₀.lam i j (F a i y) * L a i y) ∧
                  (∀ a i, ∀ y ∈ D a i, L a i y ≠ 0 ∧
                    Z₀.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * A.aK a y ∧
                    ∀ w, Z₀.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * A.τ a y w) ∧
                  (∀ c ζ a i, AtlasInChart A.O (A.ℓ 0 c ζ) a →
                    atlasCoord A.φ (A.ℓ 0 c ζ) a ∈ D a i → AtlasInChart Z₀.O (Z₀.ℓ 0 c ζ) i →
                    A.κ c ζ a = L a i (atlasCoord A.φ (A.ℓ 0 c ζ) a) * Z₀.κ c ζ i) ∧
                  ∀ a b i j y, y ∈ A.O a b → y ∈ D a i → A.φ a b y ∈ D b j →
                    let z := A.φ a b y
                    A.β a b y - L a i y ^ 6 * Z₀.β i j (F a i y) =
                      A.lam a b y ^ 6 * v b j z - v a i y ∧
                    (L a i y)⁻¹ ^ 6 * A.β a b y - Z₀.β i j (F a i y) =
                      Z₀.lam i j (F a i y) ^ 6 * ((L b j z)⁻¹ ^ 6 * v b j z) -
                        (L a i y)⁻¹ ^ 6 * v a i y) ∧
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
