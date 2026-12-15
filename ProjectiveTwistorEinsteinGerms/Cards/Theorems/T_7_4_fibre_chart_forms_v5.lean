module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- The class primitive transported to an independent ordinary object is a
holomorphic threefold cochain in the registered atlas. On every incidence
chart its weight-six read is forced by the Laurent splitting.
The same section map transports the volume and selected one-form with the
fourth and second powers of the initialized root. It realizes the spin
action on the lines, and the root has the actual transition on overlaps. -/
def T_7_4_fibre_chart_forms_v5 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
    ∃ (g h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
      (χ : Point → Point) (A B : Point → Matrix SpinIndex SpinIndex ℂ)
      (E_W : Point → Matrix Index Index ℂ)
      (u_W : Point → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ))
      (k_W : Point → Bool → ℂ → ι → ℂ)
      (Ψ : Point → (Fin 4 → SpinIndex) → ℂ),
      IsOrdinaryPhysicalScale W.O W.φ W.ℓ W.lam W.aK W.τ g ∧
      IsMarkedEinsteinGerm Λ g ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E_q ∧
      generationPlus (ordinaryTupleDecodeInput Λ W) = germPlusRecord Λ h ∧
      generationMinus (ordinaryTupleDecodeInput Λ W) = negMasslessFreeRecord Ψ ∧
      AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0 ∧
      ActualNonlinearMetricPullback.pullback χ g =ᶠ[𝓝 (0 : MPt)] h ∧
      B 0 = 1 ∧ (∀ i j, AnalyticAt ℂ (fun x => B x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), (A x).det = 1 ∧ (B x).det = 1 ∧
        ActualNonlinearMetricPullback.jacobian χ x * E_q x =
          E_W (χ x) * SpinTransportProduct.productMatrix (A x) (B x)) ∧
      (∀ᶠ x in 𝓝 (0 : Point),
        IsLineEmbedding W.O W.φ (W.ℓ x) ∧
        IsOrdinaryMarking W.O W.φ (fun y => W.ℓ (x + (E_W x).mulVec y)) (u_W x) ∧
        IsLineCentralCalibration W.O W.φ W.lam W.τ (W.ℓ x) (k_W x) ∧
        IsOrdinaryRootCalibration W.O W.φ (fun y => W.ℓ (x + (E_W x).mulVec y)) W.aK (k_W x) (u_W x)) ∧
      (∀ a ζ i, AtlasInChart W.O (W.ℓ 0 a ζ) i → k_W 0 a ζ i = W.κ a ζ i) ∧
      ∀ (Z : OrdinaryTuple Bool) (h' : MetricField) (ρ' : ℝ) (E' : Point → Matrix Index Index ℂ)
       (R' r' ε' : ℝ) (H' : Bool → Point × ℂ → Fin 3 → ℂ)
       (Γ' : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
       IsNormalizedQuotientOrdinary Λ h' ρ' E' R' r' ε' Z.U Z.O Z.φ H' Γ' Z.aK Z.τ Z.β Z.κ →
       Z.ℓ = e1QuotientSkyLine H' → Z.lam = e1TwoChartBundleTrans h' E' Z.φ Γ' →
       OrdinaryTupleComparable Z W →
       (h =ᶠ[𝓝 (0 : MPt)] h' ∧ E_q =ᶠ[𝓝 (0 : MPt)] E' ∧
       Ψ =ᶠ[𝓝 (0 : MPt)] e1CurvedContour2Chart h' E' H' Γ' (Z.β false true)) ∧
      let L := fun (a : Bool) (p : Point × ℂ) =>
        W.ℓ (χ p.1) a (spinMobius (B p.1) a p.2)
      let K := fun (a : Bool) (i : ι) (p : Point × ℂ) =>
        spinMobiusMult (B p.1) a p.2 * k_W (χ p.1) a (spinMobius (B p.1) a p.2) i
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (F : ℂ → ℂ) (b : Bool → ι → ℂ → ℂ) (V : Bool → ι → Set ℂ),
      (∀ a i, IsOpen (V a i) ∧ ∀ z ∈ V a i, AtlasInChart W.O (L a (x,z)) i) →
      (∀ a z, ‖z‖ < 4/3 → ∃ i, z ∈ V a i) →
      ContinuousOn F (sphere 0 1) →
      (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) →
      let c := fun a i j (z : ℂ) => (K a i (x,z))⁻¹ ^ 6 * W.β i j (atlasCoord W.φ (L a (x,z)) i)
      (∀ a i j z, z ∈ V a i → z ∈ V a j → c a i j z = b a j z - b a i z) →
      (∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 → z ∈ V false i → z⁻¹ ∈ V true j →
        c false i j z - F z = z ^ (-6 : ℤ) * b true j z⁻¹ - b false i z) →
      ∀ B', Ψ x B' = e1Spin4Contour (fun u => F u.2) x B') ∧
      let Y := fun a u => L a (e1AlphaSection a u)
      let M := fun a i u => (K a i (e1AlphaSection a u))⁻¹ ^ 6
      let N := fun a i u => (K a i (e1AlphaSection a u))⁻¹
      let F := fun a i y => atlasCoord W.φ (Y a y) i
      ∃ (δ P R : ℝ) (D : Bool → ι → (Fin 3 → ℂ) → ℂ),
        0 < δ ∧ 1 < R ∧ R < P ∧ R ≤ 6/5 ∧
        (∀ a, e1QuotientBox δ P ⊆ Z.U a) ∧
        (∀ a i, DifferentiableOn ℂ (D a i)
          {y | y ∈ e1QuotientBox δ P ∧ AtlasInChart W.O (Y a y) i}) ∧
        (∀ᶠ x in 𝓝 (0 : Point), ∀ a z, ‖z‖ ≤ (1 : ℝ) →
          AtlasSame W.O W.φ (L a (x,z)) (Y a (H' a (x,z)))) ∧
        (∀ a i z, ‖z‖ ≤ (1 : ℝ) → AtlasInChart W.O (Y a ![0,0,z]) i →
          ∀ᶠ y in 𝓝 (![0,0,z] : Fin 3 → ℂ),
            AtlasInChart W.O (Y a y) i ∧ DifferentiableAt ℂ (N a i) y ∧ N a i y ≠ 0 ∧
            W.aK i (F a i y) * (transJac (F a i) y).det =
              N a i y ^ 4 * ((if a then (1 : ℂ) else -1) * ((E' (alphaSection a y).1)⁻¹).det *
                (alphaFreeMinor E' a (alphaSection a y)).det) ∧
            (∀ j : Fin 3, W.τ i (F a i y) (fderiv ℂ (F a i) y (Pi.single j 1)) =
              N a i y ^ 2 * alphaThetaForm h' E' a (alphaSection a y) (alphaSectionVec a j)) ∧
            ∀ j, AtlasInChart W.O (Y a y) j →
              N a j y = W.lam i j (F a i y) * N a i y ∧
              0 - N a i y ^ 6 * W.β i j (F a i y) = D a j y - D a i y) ∧
        (∀ z : ℂ, R⁻¹ < ‖z‖ → ‖z‖ < R →
          ∀ᶠ y in 𝓝 (![0,0,z] : Fin 3 → ℂ), y ∈ e1QuotientBox δ P ∧ y ∈ Z.O false true ∧
          Z.φ false true y ∈ e1QuotientBox δ P ∧
          ∀ i j, AtlasInChart W.O (Y false y) i →
            AtlasInChart W.O (Y true (Z.φ false true y)) j →
            atlasCoord W.φ (Y false y) i ∈ W.O i j ∧
            W.φ i j (atlasCoord W.φ (Y false y) i) = atlasCoord W.φ (Y true (Z.φ false true y)) j ∧
            N true j (Z.φ false true y) * Z.lam false true y =
              W.lam i j (F false i y) * N false i y ∧
            Z.β false true y - M false i y * W.β i j (atlasCoord W.φ (Y false y) i) =
              Z.lam false true y ^ 6 * D true j (Z.φ false true y) - D false i y) ∧
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (F : ℂ → ℂ) (b : Bool → ι → ℂ → ℂ) (V : Bool → ι → Set ℂ),
          (∀ a i, IsOpen (V a i) ∧ ∀ z ∈ V a i, AtlasInChart W.O (L a (x,z)) i) →
          (∀ a z, ‖z‖ < 4/3 → ∃ i, z ∈ V a i) →
          (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) →
          let c := fun a i j (z : ℂ) => (K a i (x,z))⁻¹ ^ 6 * W.β i j (atlasCoord W.φ (L a (x,z)) i)
          (∀ a i j z, z ∈ V a i → z ∈ V a j → c a i j z = b a j z - b a i z) →
          (∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 → z ∈ V false i → z⁻¹ ∈ V true j →
            c false i j z - F z = z ^ (-6 : ℤ) * b true j z⁻¹ - b false i z) →
          ∀ v : Bool → ℂ → ℂ, (∀ a, DifferentiableOn ℂ (v a) (ball 0 R)) →
          (∀ z : ℂ, R⁻¹ < ‖z‖ → ‖z‖ < R →
            e1QuotientPullback h' E' H' Γ' (Z.β false true) (x,z) - F z =
              z ^ (-6 : ℤ) * v true z⁻¹ - v false z) →
          ∀ a i z, z ∈ ball (0 : ℂ) R → z ∈ V a i →
            v a z - b a i z =
              e1ParallelFactor6 h' E' Γ' a (e1AlphaFree a x) (H' a (x,z)) * D a i (H' a (x,z))

end ProjectiveTwistorEinsteinGerms.Cards
end
