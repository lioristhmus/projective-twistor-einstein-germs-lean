module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

/-!
# The canonical frame read from an arbitrary chart representative (Proposition 4.2, 600)

`skyFrameRep F γ P Tm r e φ x k c ζ i`: the coordinate tractor basis vector `e_k` at `x`,
parallel transported along the null geodesic from `x` with initial direction `F(x)(nullDir c ζ)`
up to its hit `skyBranch … x c ζ` in the hit chart `c`, read in the frame `(1, F(y), 1)` of that
chart, and carried to the chart `i` by `tractorTransition`. The frame `skyFrame` of
`D_4_2_ray_frame` is `skyFrameRep` at the normalized representative
`(skyChart a b z, skyCoord a b z)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The canonical frame at the representative `(c, ζ)` of a sky point, read in the chart `i`. -/
def skyFrameRep {ι : Type} (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (Tm r : ℝ) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    MPt → Fin 6 → Bool × Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
  fun x k c ζ i =>
    (tractorTransition F γ P Tm e φ (e.symm c) i (skyBranch F γ Tm r x c ζ).1).mulVec
      (tractorFrameVec F P x ((F x).mulVec (nullDir c ζ)) (skyBranch F γ Tm r x c ζ).2.2
        (hitBase c (skyBranch F γ Tm r x c ζ).1) k)

end ProjectiveTwistorEinsteinGerms.Cards
