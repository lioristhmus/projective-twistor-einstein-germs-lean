module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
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

/-- Comparison on the actual lines. Every comparable normalized quotient
reads the same negative field. The simultaneous change of marked point and
spin frame, calibration and Cech split use one incidence representative. -/
def T_7_4_joint_incidence_quotient_v4 : Prop :=
  ∀ {k : ℕ} {ι : Type} {Ω U : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι) (l : GenerationParam k → ℂ)
    (g : GenerationParam k → MetricField),
    IsOrdinaryRepresentativeFamilyV4 Ω W → IsOpen U → U ⊆ Ω →
    (∀ p ∈ U, ∀ i j, AnalyticAt ℂ (fun t : GenerationParam k × MPt =>
      g t.1 t.2 i j) (p,0)) →
    (∀ p ∈ U, ∀ᶠ t : GenerationParam k × MPt in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
      (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i)) →
    (∀ q ∈ U, let Z := W q
      IsOrdinaryTuple (l q) Z ∧ IsMarkedEinsteinGerm (l q) (g q) ∧
      ∀ h : MetricField, IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ h →
        h =ᶠ[𝓝 (0 : MPt)] g q) →
    ∃ Ψ : GenerationParam k → Point → (Fin 4 → SpinIndex) → ℂ,
      (∀ p ∈ U, generationPlus (ordinaryTupleDecodeInput (l p) (W p)) =
        germPlusRecord (l p) (g p) ∧ generationMinus (ordinaryTupleDecodeInput (l p) (W p)) =
        negMasslessFreeRecord (Ψ p)) ∧
      (∀ p ∈ U, (∀ (Z : OrdinaryTuple Bool) (h' : MetricField) (ρ' : ℝ) (E' : Point → Matrix Index Index ℂ)
       (R' r' ε' : ℝ) (H' : Bool → Point × ℂ → Fin 3 → ℂ)
       (Γ' : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
       IsNormalizedQuotientOrdinary (l p) h' ρ' E' R' r' ε' Z.U Z.O Z.φ H' Γ' Z.aK Z.τ Z.β Z.κ →
       Z.ℓ = e1QuotientSkyLine H' → Z.lam = e1TwoChartBundleTrans h' E' Z.φ Γ' →
       OrdinaryTupleComparable Z (W p) →
       Ψ p =ᶠ[𝓝 (0 : MPt)] e1CurvedContour2Chart h' E' H' Γ' (Z.β false true))) ∧
      ∀ p ∈ U, ∃ F : GenerationParam k × Point → (Fin 4 → SpinIndex) → ℂ,
        (∀ᶠ t in 𝓝 (p,(0 : Point)), ∀ i, AnalyticAt ℂ (fun z => F z i) t) ∧
        (∀ᶠ q in 𝓝 p, q ∈ U ∧ (fun x => F (q,x)) =ᶠ[𝓝 (0 : Point)] Ψ q) ∧
      ∃ (χ : GenerationParam k × MPt → MPt)
        (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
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
        (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
          (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
            C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
          ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
            ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
            C false i j (q,x) z - F ((q,x),z) =
              z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z)) ∧
        ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
          Ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i

end ProjectiveTwistorEinsteinGerms.Cards
end
