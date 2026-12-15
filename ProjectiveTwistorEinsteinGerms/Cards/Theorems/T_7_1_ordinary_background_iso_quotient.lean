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

/-!
# Boundary B1 (§7.1, manuscript L1328–1404, L1491–1493):
# Fixed-mark background isomorphism `W ≃ (Z(g_+), β_pulled)` for any independent ordinary object

For any `Λ : ℂ` (including `Λ = 0`), any index type `{ι : Type}`, and any independent ordinary
object `W = (U, O, φ, ℓ, lam, aK, τ, β, κ)` (`IsOrdinaryObject Λ`, with no generated-image
membership hypothesis and no contactness assumption on `τ`):

1. Extracts the physical scale Einstein metric `g` (`IsMarkedEinsteinGerm Λ g`,
   `Λ = markScalarCurvature g / 4`, `∀ n, germMinusRecord Λ g n = 0`) and a fixed-mark isometric
   marked normal Einstein representative `(h, ρ, E_q)` with vanishing negative Weyl spinor
   (`negativeWeylSpinor Λ h E_q = 0`) and flat commuting normalized alpha fields on `B_{R₀} × D_4`;
2. Produces the separated two-chart short alpha-leaf quotient `Z(h)` (`IsShortLeafQuotient`), its
   descended ordinary background `(tFactor, lam_q, aK_q, τ_q, κ_q)` with physical scale `h`, and a
   pulled-back holomorphic two-chart `L_q^{-6}`-cocycle `β_pulled` on `O_q` such that BOTH
   `(Z(h), 0)` and `(Z(h), β_pulled)` satisfy `IsOrdinaryObject Λ`;
3. Constructs an actual fixed-mark 3D biholomorphic comparison `(ψ, V, V', f, f')` from `W` to
   `Z(h)` (`ψ 0 = 0`, `Dψ 0 = id`, `pullback ψ h =ᶠ[𝓝 0] g`, `ℓ_x ↦ ℓ_q (ψ x)`, `ℓ_0 ↦ ℓ_q 0`
   identically) realizing `OrdinaryComparable` in both directions between `W` and `(Z(h), β_pulled)`;
4. Proves that EVERY root- and `κ`-calibrated holomorphic line-bundle lift `(W₁, E₁)` of
   `(f : W → Z(h))` along `ℓ 0` (the unique lift from `T_7_1_comparison_naturality_and_root_lift`)
   strictly preserves the weighted 1-form `τ` (`τ_q ∘ df = E₁² · τ`) on a neighborhood `W₀` of
   `ℓ 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Boundary B1 (§7.1 milestone): every independent ordinary object `W ∈ 𝔚_Λ` (arbitrary `Λ : ℂ`
including `Λ = 0`, arbitrary index type `ι : Type`, no contactness assumption on `τ`) is
`OrdinaryComparable` to a two-chart short alpha-leaf quotient `(Z(h), β_pulled)` of a fixed-mark
isometric marked normal Einstein representative `(h, E_q)` of its physical scale `g`, via an
explicit fixed-mark 3D biholomorphic comparison `(ψ, V, V', f, f')` whose unique root- and
`κ`-calibrated bundle lift strictly preserves `τ`. -/
def T_7_1_ordinary_background_iso_quotient : Prop :=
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
      (ψ : MPt → MPt) (V : ι → Set (Fin 3 → ℂ)) (V' : Bool → Set (Fin 3 → ℂ))
      (f : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
      (f' : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)),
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
      -- (3) Explicit fixed-mark 3D biholomorphic comparison `(ψ, V, V', f, f')` from `W` to `Z(h)`
      AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0 ∧
      ActualNonlinearMetricPullback.pullback ψ h =ᶠ[𝓝 (0 : MPt)] g ∧
      IsAtlasNbhd U O φ V {p | ∃ a ζ, p = ℓ 0 a ζ} ∧
      IsAtlasNbhd U_q O_q φ_q V' {q | ∃ a ζ, q = ℓ_q 0 a ζ} ∧
      IsAtlasMapOn O φ O_q φ_q V f ∧ IsAtlasMapOn O_q φ_q O φ V' f' ∧
      (∀ p q, AtlasMapsTo O φ O_q φ_q V f p q → AtlasMapsTo O_q φ_q O φ V' f' q p) ∧
      (∀ p q, AtlasMapsTo O_q φ_q O φ V' f' q p → AtlasMapsTo O φ O_q φ_q V f p q) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∃ r_map : Bool → ℂ → Bool × ℂ, ∀ a ζ,
        AtlasMapsTo O φ O_q φ_q V f (ℓ x a ζ) (ℓ_q (ψ x) (r_map a ζ).1 (r_map a ζ).2)) ∧
      (∀ a ζ, AtlasMapsTo O φ O_q φ_q V f (ℓ 0 a ζ) (ℓ_q 0 a ζ)) ∧
      -- (4) Full `OrdinaryComparable` equivalence in both directions
      OrdinaryComparable U O φ ℓ lam aK τ β κ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q ∧
      OrdinaryComparable U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q U O φ ℓ lam aK τ β κ ∧
      -- (5) Every root- and `κ`-calibrated bundle lift along `(f : W → Z(h))` strictly preserves `τ`
      (∀ (W₁ : ι → Set (Fin 3 → ℂ)) (E₁ : ι → Bool → (Fin 3 → ℂ) → ℂ),
        IsAtlasNbhd U O φ W₁ {p | ∃ a ζ, p = ℓ 0 a ζ} →
        (∀ i, W₁ i ⊆ V i) →
        (∀ i a, DifferentiableOn ℂ (E₁ i a) {y | y ∈ W₁ i ∧ AtlasInChart O_q (f (i, y)) a}) →
        (∀ i i₂ a a₂ y y₂, y ∈ W₁ i → y₂ ∈ W₁ i₂ → AtlasSame O φ (i, y) (i₂, y₂) →
          AtlasInChart O_q (f (i, y)) a → AtlasInChart O_q (f (i₂, y₂)) a₂ →
          E₁ i₂ a₂ y₂ * lam i i₂ y = lam_q a a₂ (atlasCoord φ_q (f (i, y)) a) * E₁ i a y) →
        (∀ i a y, y ∈ W₁ i → AtlasInChart O_q (f (i, y)) a →
          E₁ i a y ≠ 0 ∧
          aK_q a (atlasCoord φ_q (f (i, y)) a) *
              (transJac (fun y' => atlasCoord φ_q (f (i, y')) a) y).det =
            E₁ i a y ^ 4 * aK i y) →
        (∀ a ζ i b, AtlasInChart O (ℓ 0 a ζ) i → atlasCoord φ (ℓ 0 a ζ) i ∈ W₁ i →
          AtlasInChart O_q (f (i, atlasCoord φ (ℓ 0 a ζ) i)) b →
          AtlasInChart O_q (ℓ_q 0 a ζ) b →
          κ a ζ i = E₁ i b (atlasCoord φ (ℓ 0 a ζ) i) * κ_q a ζ b) →
        ∃ W₀ : ι → Set (Fin 3 → ℂ),
          IsAtlasNbhd U O φ W₀ {p | ∃ a ζ, p = ℓ 0 a ζ} ∧
          (∀ i, W₀ i ⊆ W₁ i) ∧
          (∀ i a y, y ∈ W₀ i → AtlasInChart O_q (f (i, y)) a →
            ∀ w, τ_q a (atlasCoord φ_q (f (i, y)) a)
              (fderiv ℂ (fun y' => atlasCoord φ_q (f (i, y')) a) y w) =
              E₁ i a y ^ 2 * τ i y w))

end ProjectiveTwistorEinsteinGerms.Cards
