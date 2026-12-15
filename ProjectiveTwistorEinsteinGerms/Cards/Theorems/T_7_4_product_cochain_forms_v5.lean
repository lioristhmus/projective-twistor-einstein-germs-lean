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
/-- On common parameter and threefold neighborhoods the calibrated
comparison and its zero-cochain read the actual quotient representative
and the actual independent representative in the same charts. -/
def T_7_4_product_cochain_forms_v5 : Prop :=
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
    let G := fun u : (GenerationParam k × MPt) × ℂ =>
      let q := u.1.1
      e1QuotientPullback (hn q) (E' q) (H' q) (Γ' q) ((Z q).β false true) (u.1.2,u.2)
    (∀ p ∈ U, ∀ (r₀ : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ),
      0 < r₀ →
      DifferentiableOn ℂ F (ball (p,(0 : MPt)) r₀ ×ˢ
        {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) →
      (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
        ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₀ ∧ δ ≤ ε' ∧ ball p δ ⊆ U ∧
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
          ∀ C, IsCompact C → C ⊆ U → ∃ M : ℝ, ∀ u ∈ C, ‖v a (hit u)‖ ≤ M) →
    ∀ p ∈ U,
    (∀ᶠ q in 𝓝 p, ψ q =ᶠ[𝓝 (0 : MPt)] e1CurvedContour2Chart (hn q) (E' q) (H' q) (Γ' q)
      ((Z q).β false true)) →
    (∀ z : ℂ, ‖z‖ = 1 →
      let y := (![0,0,z] : Fin 3 → ℂ)
      let P := fun t : GenerationParam k × (Fin 3 → ℂ) => (Z t.1).φ false true t.2
      let L := fun t : GenerationParam k × (Fin 3 → ℂ) => (Z t.1).lam false true t.2
      let B := fun t : GenerationParam k × (Fin 3 → ℂ) => (Z t.1).β false true t.2
      AnalyticAt ℂ P (p,y) ∧ AnalyticAt ℂ L (p,y) ∧ AnalyticAt ℂ B (p,y) ∧
      ∀ᶠ t : GenerationParam k × (Fin 3 → ℂ) in 𝓝 (p,y), t.2 ∈ (Z t.1).O false true) →
    ∀ χ : GenerationParam k × MPt → MPt, AnalyticAt ℂ χ (p,0) →
    (∀ᶠ q in 𝓝 p, IsFixedMarkIsometryVia (fun x => χ (q,x)) (hn q) (g q)) →
    (∀ᶠ q in 𝓝 p, ∀ a : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 → (Z q).κ a z a = 1) →
    (∀ a, ∀ z : ℂ, ‖z‖ ≤ 1 →
      AnalyticAt ℂ (fun u : (GenerationParam k × MPt) × ℂ => H' u.1.1 a (u.1.2,u.2)) ((p,0),z)) →
    (∀ a, ∀ z : ℂ, ‖z‖ ≤ 1 →
      let y := (![0,0,z] : Fin 3 → ℂ)
      (∀ j : Fin 3, AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) =>
        (Z u.1).τ a u.2 (Pi.single j 1)) (p,y)) ∧
      AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).aK a u.2) (p,y) ∧
      ∀ᶠ u in 𝓝 (p,y), u.2 ∈ (Z u.1).U a ∧
        (∀ j : Fin 3, (Z u.1).τ a u.2 (Pi.single j 1) =
          alphaThetaForm (hn u.1) (E' u.1) a (alphaSection a u.2) (alphaSectionVec a j)) ∧
        (Z u.1).aK a u.2 = (if a then (1 : ℂ) else -1) * ((E' u.1 (alphaSection a u.2).1)⁻¹).det *
          (alphaFreeMinor (E' u.1) a (alphaSection a u.2)).det) →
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
              let y := H' u.1.1 a (u.1.2,u.2)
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
          ∀ z : ℂ, ‖z‖ = 1 →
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
                  ρ₀⁻¹ ^ 6 * d false i u

end ProjectiveTwistorEinsteinGerms.Cards
end
