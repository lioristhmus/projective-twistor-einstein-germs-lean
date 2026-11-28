module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

/-!
# The family of skies of the canonical ray geometry (Proposition 4.2, manuscript 596–598)

Explicit formulas for the sky family `Q` on the hit chart atlas.

* `skyChart a b z`, `skyCoord a b z`: the chart of `ℙ¹ × ℙ¹` in which the point with
  coordinates `z` of the chart `(a, b)` has coordinates of norm `≤ 1`, and those coordinates
  (`p1Normal` in each factor).
* `skyMult z`: the factor with `nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z)`
  (`z₁` if `‖z₁‖ > 1`, else `1`, times the same for `z₂`).
* `skyHits F γ Tm r x c z w s τ`: the geodesic from `x` with initial velocity
  `F(x)(nullDir c z)` hits the point `w` of the hit chart `c` at the time `τ` (within the time
  buffer `Tm`) with velocity `s` times the chart direction there, `s ≠ 0`.
* `skyBranch F γ Tm r x c z`: a choice of such `(w, s, τ)` (`Classical.epsilon`).
* `skyFamily F γ Tm r e x a b z`: the sky point, the branch hit in the normalized chart
  (the sky conjunct of `IsCanonicalRayOf`).
* `skyTwist F γ Tm r e φ x a b z i`: the inverse of the product of `skyMult z`, the branch
  velocity factor and the velocity factor `hitSpeed` of the hit transition from the sky chart to
  the chart `i` (a section of `𝓛 ⊗ 𝒪(-1, -1)` along the sky).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The chart of `ℙ¹ × ℙ¹` in which the point `(a, b, z)` has coordinates of norm `≤ 1`. -/
def skyChart (a b : Bool) (z : ℂ × ℂ) : Bool × Bool :=
  ((p1Normal a z.1).1, (p1Normal b z.2).1)

/-- The coordinates of the point `(a, b, z)` in the chart `skyChart a b z`. -/
def skyCoord (a b : Bool) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((p1Normal a z.1).2, (p1Normal b z.2).2)

/-- The factor `nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z)`. -/
def skyMult (z : ℂ × ℂ) : ℂ :=
  (if ‖z.1‖ ≤ 1 then 1 else z.1) * (if ‖z.2‖ ≤ 1 then 1 else z.2)

/-- The geodesic from `x` with initial velocity `F(x)(nullDir c z)` hits the point `w` of the
hit chart `c` at the time `τ` within the buffer, with velocity `s • canonDir F c w`, `s ≠ 0`. -/
def skyHits (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (Tm r : ℝ)
    (x : Point) (c : Bool × Bool) (z : ℂ × ℂ) (w : Fin 5 → ℂ) (s τ : ℂ) : Prop :=
  w ∈ canonChart r c ∧ s ≠ 0 ∧ canonHitAt F γ Tm x ((F x).mulVec (nullDir c z)) c w s τ

/-- A choice of the hit point, velocity factor and time of `skyHits` (any value if there is
none). -/
def skyBranch (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (Tm r : ℝ)
    (x : Point) (c : Bool × Bool) (z : ℂ × ℂ) : (Fin 5 → ℂ) × ℂ × ℂ :=
  Classical.epsilon fun p : (Fin 5 → ℂ) × ℂ × ℂ => skyHits F γ Tm r x c z p.1 p.2.1 p.2.2

/-- The sky family: the point `(a, b, z)` of the sky of `x` is the branch hit in the
normalized chart `skyChart a b z`. -/
def skyFamily {ι : Type} (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Tm r : ℝ) (e : ι ≃ Bool × Bool) : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) :=
  fun x a b z => (e.symm (skyChart a b z),
    (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1)

/-- The section of `𝓛 ⊗ 𝒪(-1, -1)` along the sky of `x`, read in the chart `i`. -/
def skyTwist {ι : Type} (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Tm r : ℝ) (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    MPt → Bool → Bool → ℂ × ℂ → ι → ℂ :=
  fun x a b z i => (skyMult z * (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1 *
    hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) i (skyFamily F γ Tm r e x a b z).2)⁻¹

end ProjectiveTwistorEinsteinGerms.Cards
