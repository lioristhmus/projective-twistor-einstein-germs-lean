module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields

/-!
# Differential form and frame helpers for twistor-space descent (Lemma 7.2, Block PB)

Defines:
* `alphaVec5`: standard coordinate identification `Point × ℂ → (Fin 5 → ℂ)`;
* `alphaThreeForm`: the weighted relative 3-form `det(E⁻¹) · det₅(L₀, L₁, ·, ·, ·)` on `Point × ℂ`;
* `alphaSectionVec`: coordinate basis tangent vectors along `alphaSection a`;
* `alphaDualSpinor` and `alphaPureSpinVec`: standard dual primed spinor `o_a` and pure spinor
  vectors `e_A ⊗ o` used to construct the universal marking `u_A` of `N_{ℓ_x/Z_+} ≅ S_x ⊗ 𝒪(1)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

/-- Coordinate identification `Point × ℂ → (Fin 5 → ℂ)` ordered as
`((0,0), (0,1), (1,0), (1,1), ζ)`. -/
def alphaVec5 (W : Point × ℂ) : Fin 5 → ℂ :=
  ![W.1 (0, 0), W.1 (0, 1), W.1 (1, 0), W.1 (1, 1), W.2]

/-- Weighted relative holomorphic 3-form `det(E⁻¹) · det₅(L₀, L₁, W₀, W₁, W₂)` on `Point × ℂ`
in `ℙ¹` chart `a` (with sign `(if a then -1 else 1)` matching the `𝒪(-4) ≅ K_{Z_+}` root calibration). -/
def alphaThreeForm (h : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (p : Point × ℂ) (W₀ W₁ W₂ : Point × ℂ) : ℂ :=
  (if a then (-1 : ℂ) else 1) * ((E p.1)⁻¹).det *
    (Matrix.of ![alphaVec5 (alphaField h E a 0 p), alphaVec5 (alphaField h E a 1 p),
      alphaVec5 W₀, alphaVec5 W₁, alphaVec5 W₂]).det

/-- The `j`-th coordinate basis tangent vector along the transversal section `alphaSection a`. -/
def alphaSectionVec (a : Bool) (j : Fin 3) : Point × ℂ :=
  alphaSection a (Pi.single j 1)

/-- Standard complementary primed spinor `o_a` in `ℙ¹` chart `a`: `(1, 0)` north, `(0, 1)` south. -/
def alphaDualSpinor (a : Bool) : SpinIndex → ℂ :=
  if a then ![0, 1] else ![1, 0]

/-- Pure spinor tangent vector `e_A ⊗ o ∈ Point = (SpinIndex × SpinIndex → ℂ)`. -/
def alphaPureSpinVec (A : SpinIndex) (o : SpinIndex → ℂ) : Point :=
  fun idx => if idx.1 = A then o idx.2 else 0

end ProjectiveTwistorEinsteinGerms.Cards
