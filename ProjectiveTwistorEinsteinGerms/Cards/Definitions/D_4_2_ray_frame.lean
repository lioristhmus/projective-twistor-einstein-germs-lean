module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

/-!
# The canonical reconstruction frame along the skies (Proposition 4.2, manuscript 600–601)

* `skyFrame F γ P Tm r e φ x k a b z i`: the coordinate tractor basis vector `e_k` at `x`,
  parallel transported (`P`) along the null geodesic from `x` with the normalized initial
  direction `F(x)(nullDir c₀ ζ₀)` (`c₀ = skyChart a b z`, `ζ₀ = skyCoord a b z`) up to its hit
  `skyBranch` in the hit chart `c₀`, read in the frame `(1, F(y₀), 1)` of that chart
  (`tractorFrameVec`), and carried to the chart `i` by the bundle transition
  `tractorTransition` at the hit point.
* `skyTransl F γ Tm r e φ x a b z i`: the inverse of the section `skyTwist` of `𝓛 ⊗ 𝒪(-1,-1)`
  times the translation generator `tractorT` at the chart-`i` coordinates of the sky point
  (a section of the translation line twisted by `𝒪(1,1)` along the sky of `x`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The canonical frame along the sky of `x`, read in the chart `i`. -/
def skyFrame {ι : Type} (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (Tm r : ℝ) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
  fun x k a b z i =>
    (tractorTransition F γ P Tm e φ (e.symm (skyChart a b z)) i
        (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1).mulVec
      (tractorFrameVec F P x ((F x).mulVec (nullDir (skyChart a b z) (skyCoord a b z)))
        (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.2
        (hitBase (skyChart a b z) (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1)
        k)

/-- The section `(skyTwist)⁻¹ • T` of the translation line twisted by `𝒪(1,1)` along the sky
of `x`, read in the chart `i`. -/
def skyTransl {ι : Type} (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Tm r : ℝ) (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    MPt → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
  fun x a b z i => (skyTwist F γ Tm r e φ x a b z i)⁻¹ •
    tractorT e i (atlasCoord φ (skyFamily F γ Tm r e x a b z) i)

end ProjectiveTwistorEinsteinGerms.Cards
