module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import Mathlib.Analysis.Calculus.VectorField

/-!
# Integrability and commuting normalization of the projective alpha distribution (Lemma 7.2, E.6)

For a marked normal Einstein metric `g` on `B_ρ` with radial orthonormal frame `E` whose negative
Weyl spinor vanishes on `B_ρ`:
1. The frame connection `frameConnMatrix g E` is analytic and `η`-skew on `B_ρ`, and vanishes at
   the mark `0`.
2. For every `x ∈ B_ρ`, chart `a`, angle `ζ`, unprimed index `A`, and arbitrary tangent `v`,
   the primed spin curvature satisfies `π_{A'} F_B(X_A, v)^{A'}_{B'} π^{B'} = 0`
   (covering both alpha involutivity when `v = X_B` and basicness of `π_{A'} Dπ^{A'}` for all `v`),
   and `F_B(X_0, X_1) · π = 0` as a 2-spinor.
3. The horizontal alpha fields `(L_0, L_1)` are involutive: `[L_0, L_1] ∈ span(L_0, L_1)` on
   `B_ρ × ℂ` in both charts `a = false, true`.
4. On a uniform product parent `B_{R₀} × D_4` (`0 < R₀ ≤ ρ`), the normalized fields `(E_0, E_1)`
   are analytic, satisfy `d(free^B)(E_A) = δ^B_A`, commute (`[E_0, E_1] = 0`), respect the `ℙ¹`
   chart transition `ζ ↦ ζ⁻¹`, and the relative tautological line connection `alphaRelConn` is
   closed (`E_0(α_1) = E_1(α_0)`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Topology

/-- Block AQ main theorem: vanishing negative Weyl spinor implies integrability of the
projective alpha distribution, commuting normalized fields on a uniform parent, and
primed curvature vanishing / closedness of the relative line connection. -/
def T_7_2_alpha_integrable : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0) →
    (∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix g E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix g E x m)) ∧
    (∀ m : Index, frameConnMatrix g E 0 m = 0 ∧
      primedSpinConn g E 0 m = 0 ∧ unprimedSpinConn g E 0 m = 0) ∧
    (∀ x ∈ ball (0 : Point) ρ, ∀ (a : Bool) (ζ : ℂ) (A : SpinIndex) (v : Point),
      alphaSpinQuad (primedCurvature g E x (alphaSpaceVec E a A (x, ζ)) v) a ζ = 0) ∧
    (∀ x ∈ ball (0 : Point) ρ, ∀ (a : Bool) (ζ : ℂ),
      (primedCurvature g E x (alphaSpaceVec E a 0 (x, ζ)) (alphaSpaceVec E a 1 (x, ζ))).mulVec
        (alphaPiUp a ζ) = 0) ∧
    (∀ x ∈ ball (0 : Point) ρ, ∀ (a : Bool) (ζ : ℂ),
      ∃ c₀ c₁ : ℂ,
        VectorField.lieBracket ℂ (alphaField g E a 0) (alphaField g E a 1) (x, ζ) =
          c₀ • alphaField g E a 0 (x, ζ) + c₁ • alphaField g E a 1 (x, ζ)) ∧
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ ρ ∧
      ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor E a p).det ≠ 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm g E a A) p ∧
          alphaFree a (alphaFieldNorm g E a A p).1 = Pi.single A 1 ∧
          alphaThetaForm g E a p (alphaFieldNorm g E a A p) = 0) ∧
        VectorField.lieBracket ℂ (alphaFieldNorm g E a 0) (alphaFieldNorm g E a 1) p = 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn g E a A) p) ∧
        fderiv ℂ (alphaRelConn g E a 1) p (alphaFieldNorm g E a 0 p) =
          fderiv ℂ (alphaRelConn g E a 0) p (alphaFieldNorm g E a 1 p)

end ProjectiveTwistorEinsteinGerms.Cards
