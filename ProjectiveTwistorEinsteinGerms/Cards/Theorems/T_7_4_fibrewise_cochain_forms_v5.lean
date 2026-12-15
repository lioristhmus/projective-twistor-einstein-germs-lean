module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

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
/-- Read the actual weight-six zero-cochain on the two threefold charts
from any joint Laurent splitting in the incidence variables. Use exactly
the given joint normal isometry, and keep the lift on both central discs,
its transition, the one-form and volume identities on each fibre germ. -/
def T_7_4_fibrewise_cochain_forms_v5 : Prop :=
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
  ∀ (Z : GenerationParam k → OrdinaryTuple Bool)
    (hn : GenerationParam k → MetricField)
    (E' : GenerationParam k → Point → Matrix Index Index ℂ)
    (ρ' R' r' ε' : ℝ)
    (H' : GenerationParam k → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ' : GenerationParam k → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ : GenerationParam k → Point → (Fin 4 → SpinIndex) → ℂ),
    (∀ q ∈ U, let A := Z q
      A.ℓ = e1QuotientSkyLine (H' q) ∧
      A.lam = e1TwoChartBundleTrans (hn q) (E' q) A.φ (Γ' q) ∧
      IsNormalizedQuotientOrdinary (l q) (hn q) ρ' (E' q) R' r' ε' A.U A.O A.φ (H' q) (Γ' q)
        A.aK A.τ A.β A.κ) →
    (∀ q ∈ U, OrdinaryTupleComparable (Z q) (W q)) →
    (∀ q ∈ U, ψ q =ᶠ[𝓝 (0 : MPt)] e1CurvedContour2Chart (hn q) (E' q) (H' q) (Γ' q)
      ((Z q).β false true)) →
    let G := fun u : (GenerationParam k × MPt) × ℂ =>
      let q := u.1.1
      e1QuotientPullback (hn q) (E' q) (H' q) (Γ' q) ((Z q).β false true) (u.1.2,u.2)
    ∀ p ∈ U,
    ∀ χ : GenerationParam k × MPt → MPt, AnalyticAt ℂ χ (p,0) →
    (∀ᶠ q in 𝓝 p, IsFixedMarkIsometryVia (fun x => χ (q,x)) (hn q) (g q)) →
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
        let N := fun a i q y => (K a i (hit a q y).1 (hit a q y).2)⁻¹
        ∀ᶠ q in 𝓝 p, ∀ v : Bool → (GenerationParam k × MPt) × ℂ → ℂ,
          (∀ᶠ x in 𝓝 (0 : MPt),
            (∀ a, DifferentiableOn ℂ (fun z => v a ((q,x),z)) (ball (0 : ℂ) (6/5))) ∧
            ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
              G ((q,x),z) - F ((q,x),z) =
                z ^ (-6 : ℤ) * v true ((q,x),z⁻¹) - v false ((q,x),z)) →
          let d := fun a i y => v a (hit a q y) - b a i (hit a q y)
          (∀ a z, ‖z‖ ≤ (1 : ℝ) → ∀ᶠ x in 𝓝 (0 : MPt),
            AtlasSame (W q).O (W q).φ (L a (q,x) z) (Y a q (H' q a (x,z)))) ∧
          (∀ a i z, ‖z‖ ≤ (1 : ℝ) → hit a q ![0,0,z] ∈ V a i →
            Y a q ![0,0,z] = (W q).ℓ 0 a z ∧ N a i q ![0,0,z] = ((W q).κ a z i)⁻¹ ∧
            ∀ᶠ y in 𝓝 (![0,0,z] : Fin 3 → ℂ),
              DifferentiableAt ℂ (N a i q) y ∧ N a i q y ≠ 0 ∧
              R a i (hit a q y) = N a i q y ^ 6 ∧
              (W q).aK i (Yc a i q y) * (transJac (Yc a i q) y).det =
                N a i q y ^ 4 * ((if a then (1 : ℂ) else -1) * ((E' q (alphaSection a y).1)⁻¹).det *
                  (alphaFreeMinor (E' q) a (alphaSection a y)).det) ∧
              (∀ j : Fin 3, (W q).τ i (Yc a i q y) (fderiv ℂ (Yc a i q) y (Pi.single j 1)) =
                N a i q y ^ 2 * alphaThetaForm (hn q) (E' q) a (alphaSection a y) (alphaSectionVec a j)) ∧
              ∀ j, hit a q y ∈ V a j →
                N a j q y = (W q).lam i j (Yc a i q y) * N a i q y ∧
                0 - N a i q y ^ 6 * (W q).β i j (Yc a i q y) = d a j y - d a i y) ∧
          ∀ z : ℂ, ‖z‖ = 1 →
            ∀ᶠ y in 𝓝 (![0,0,z] : Fin 3 → ℂ), y ∈ (Z q).O false true ∧
              ∀ i j, hit false q y ∈ V false i → hit true q ((Z q).φ false true y) ∈ V true j →
              let y' := (Z q).φ false true y
              Yc false i q y ∈ (W q).O i j ∧
              (W q).φ i j (Yc false i q y) = Yc true j q y' ∧
              N true j q y' * (Z q).lam false true y =
                (W q).lam i j (Yc false i q y) * N false i q y ∧
              (Z q).β false true y -
                R false i (hit false q y) * (W q).β i j (Yc false i q y) =
                  (Z q).lam false true y ^ 6 * (v true (hit true q y') - b true j (hit true q y')) -
                    (v false (hit false q y) - b false i (hit false q y))

end ProjectiveTwistorEinsteinGerms.Cards
end
