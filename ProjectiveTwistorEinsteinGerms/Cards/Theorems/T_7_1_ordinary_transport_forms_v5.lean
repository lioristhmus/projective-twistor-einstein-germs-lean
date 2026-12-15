module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import Mathlib.Analysis.Calculus.VectorField
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback


@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Every independent ordinary representative has a marked normal quotient.
The inverse chart comparison and the cocycle comparison below use the same
second spin factor B and the same ordinary line calibration. Retain
the lift on the full section domain, including its calibrated sign,
transition law, selected form, volume and sixth power. -/
def T_7_1_ordinary_transport_forms_v5 : Prop :=
  ∀ {ι : Type} {Λ : ℂ}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ},
    IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ →
    ∃ (g h : MetricField) (ρ R₀ r : ℝ) (E_q : Point → Matrix Index Index ℂ)
      (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
      (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
      (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
      (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β_pulled : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ_q : Bool → ℂ → Bool → ℂ)
      (χ : Point → Point) (A B : Point → Matrix SpinIndex SpinIndex ℂ)
      (E_W : Point → Matrix Index Index ℂ)
      (u_W : Point → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ))
      (k_W : Point → Bool → ℂ → ι → ℂ)
      (f' : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ))
      (b₀ : Bool → ι → (Fin 3 → ℂ) → ℂ),
      -- (1) Physical scale `g` of `W` and fixed-mark isometric marked normal representative `(h, ρ, E_q)`
      IsOrdinaryPhysicalScale O φ ℓ lam aK τ g ∧
      IsMarkedEinsteinGerm Λ g ∧
      Λ = markScalarCurvature g / 4 ∧
      (∀ n : ℕ, germMinusRecord Λ g n = 0) ∧
      IsMarkedEinsteinGerm Λ h ∧
      IsMarkedNormalEinsteinOn Λ h ρ ∧
      IsRadialFrameOn h ρ E_q ∧
      FixedMarkIsometric g h ∧
      FixedMarkIsometric h g ∧
      (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor Λ h E_q x A B C D = 0) ∧
      -- (2) Flat commuting alpha parent, separated short-leaf quotient `Z(h)`, and descended data
      0 < R₀ ∧ R₀ ≤ ρ ∧
      (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor E_q a p).det ≠ 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E_q a A) p ∧
          alphaFree a (alphaFieldNorm h E_q a A p).1 = Pi.single A 1) ∧
        VectorField.lieBracket ℂ (alphaFieldNorm h E_q a 0) (alphaFieldNorm h E_q a 1) p = 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E_q a A) p) ∧
        fderiv ℂ (alphaRelConn h E_q a 1) p (alphaFieldNorm h E_q a 0 p) =
          fderiv ℂ (alphaRelConn h E_q a 0) p (alphaFieldNorm h E_q a 1 p)) ∧
      IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q ∧
      (∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
        (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_q a)) ∧
      (∀ a, ∀ z ∈ U_q a, tFactor a 0 z = 1 ∧
        ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0) ∧
      (∀ a, ∀ z ∈ O_q a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ‖(WithLp.toLp 2 (Γ_q a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
        lam_q a (!a) z =
          tFactor (!a) (alphaFree (!a) (Γ_q a lam₀ z).1) (φ_q a (!a) z) /
            (tFactor a lam₀ z * (Γ_q a lam₀ z).2)) ∧
      (∀ a, ∀ z ∈ U_q a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
        tFactor a lam₀ z ^ 2 * alphaThetaForm h E_q a (Γ_q a lam₀ z) W =
          τ_q a z (fderiv ℂ (H_q a) (Γ_q a lam₀ z) W)) ∧
      IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q (fun _ _ _ => 0) κ_q ∧
      IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q ∧
      IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q h ∧
      OrdinaryComparable U O φ ℓ lam aK τ β κ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q ∧
      OrdinaryComparable U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q U O φ ℓ lam aK τ β κ ∧
      AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0 ∧
      ActualNonlinearMetricPullback.pullback χ g =ᶠ[𝓝 (0 : MPt)] h ∧
      B 0 = 1 ∧ (∀ i j, AnalyticAt ℂ (fun x => B x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), (A x).det = 1 ∧ (B x).det = 1 ∧
        ActualNonlinearMetricPullback.jacobian χ x * E_q x =
          E_W (χ x) * SpinTransportProduct.productMatrix (A x) (B x)) ∧
      (∀ᶠ x in 𝓝 (0 : Point),
        IsLineEmbedding O φ (ℓ x) ∧
        IsOrdinaryMarking O φ (fun y => ℓ (x + (E_W x).mulVec y)) (u_W x) ∧
        IsLineCentralCalibration O φ lam τ (ℓ x) (k_W x) ∧
        IsOrdinaryRootCalibration O φ (fun y => ℓ (x + (E_W x).mulVec y)) aK (k_W x) (u_W x)) ∧
      (∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → k_W 0 a ζ i = κ a ζ i) ∧
      (∀ a, ∀ z ∈ U_q a, ∀ t ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ X Y Z : Point × ℂ,
        tFactor a t z ^ 4 * alphaThreeForm h E_q a (Γ_q a t z) X Y Z =
          aK_q a z * (Matrix.of ![fderiv ℂ (H_q a) (Γ_q a t z) X,
            fderiv ℂ (H_q a) (Γ_q a t z) Y, fderiv ℂ (H_q a) (Γ_q a t z) Z]).det) ∧
      IsAtlasMapOn O_q φ_q O φ U_q f' ∧
      (∀ a i, DifferentiableOn ℂ (b₀ a i) {z | z ∈ U_q a ∧ AtlasInChart O (f' (a,z)) i}) ∧
      let F := fun (a : Bool) (p : Point × ℂ) =>
        ℓ (χ p.1) a (spinMobius (B p.1) a p.2)
      let K := fun (a : Bool) (i : ι) (p : Point × ℂ) =>
        spinMobiusMult (B p.1) a p.2 * k_W (χ p.1) a (spinMobius (B p.1) a p.2) i
      (∃ (L : Bool → ι → (Fin 3 → ℂ) → ℂ) (s : ℂ),
        s ^ 2 = 1 ∧
        (∀ a i y, L a i y = s * (K a i (alphaSection a y))⁻¹) ∧
        (∀ a i, DifferentiableOn ℂ (L a i) {y | y ∈ U_q a ∧ AtlasInChart O (f' (a,y)) i}) ∧
        (∀ a b i j y z, y ∈ U_q a → z ∈ U_q b → AtlasSame O_q φ_q (a,y) (b,z) →
          AtlasInChart O (f' (a,y)) i → AtlasInChart O (f' (b,z)) j →
          L b j z * lam_q a b y = lam i j (atlasCoord φ (f' (a,y)) i) * L a i y) ∧
        (∀ a i y, y ∈ U_q a → AtlasInChart O (f' (a,y)) i →
          L a i y ≠ 0 ∧
          aK i (atlasCoord φ (f' (a,y)) i) * (transJac (fun u => atlasCoord φ (f' (a,u)) i) y).det =
            L a i y ^ 4 * aK_q a y ∧
          ∀ w, τ i (atlasCoord φ (f' (a,y)) i) (fderiv ℂ (fun u => atlasCoord φ (f' (a,u)) i) y w) =
            L a i y ^ 2 * τ_q a y w) ∧
        ∀ a ζ b i, AtlasInChart O_q (ℓ_q 0 a ζ) b →
          atlasCoord φ_q (ℓ_q 0 a ζ) b ∈ U_q b →
          AtlasInChart O (f' (b, atlasCoord φ_q (ℓ_q 0 a ζ) b)) i →
          AtlasInChart O (ℓ 0 a ζ) i →
          κ_q a ζ b = L b i (atlasCoord φ_q (ℓ_q 0 a ζ) b) * κ a ζ i) ∧
      (∀ a, ∀ z ∈ U_q a, ∀ t ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        AtlasSame O φ (F a (Γ_q a t z)) (f' (a,z))) ∧
      (∀ a, ∀ z ∈ U_q a, ∀ i, AtlasInChart O (f' (a,z)) i →
        ∀ t ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a t z * K a i (Γ_q a t z) =
          K a i (alphaSection a z)) ∧
      ∀ a b i j z, z ∈ O_q a b → AtlasInChart O (f' (a,z)) i →
        AtlasInChart O (f' (b,φ_q a b z)) j →
        β_pulled a b z = (K a i (alphaSection a z))⁻¹ ^ 6 * β i j (atlasCoord φ (f' (a,z)) i) +
          lam_q a b z ^ 6 * b₀ b j (φ_q a b z) - b₀ a i z

end ProjectiveTwistorEinsteinGerms.Cards
