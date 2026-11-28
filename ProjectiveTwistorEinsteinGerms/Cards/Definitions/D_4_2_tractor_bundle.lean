module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

/-!
# The canonical tractor bundle on the hit chart atlas (Proposition 4.2, manuscript 534–551, 600–601)

Explicit formulas for the bundle data of the canonical ray geometry (the components `G, H, I, Y, T`
of `IsCanonicalRayOf`) and for the reconstruction frame data `(A, ιI, ξ, Hm)`.

* `trFormAt m u u' = σρ' + ρσ' + m(μ, μ')` (coordinate tractor form for the metric matrix `m`),
  `trFormMatAt m` its Gram matrix in the standard basis of `ℂ⁶`. `trForm = trFormAt metric`.
* `trI Λ = (1, 0, -Λ/6)`, `trX = (0, 0, 1)`, `trTheta v = (0, v, 0)`.
* `trFrameMat F` is the matrix of `u ↦ trFrame F u` (frame `(1, F, 1)` to coordinates).
* `trConnCLM Λ g y l k : Point →L[ℂ] ℂ` is `v ↦ Σ_a v^a trConn Λ g y e_a e_k l`, the connection matrix
  of the canonical tractor connection in coordinate components (`D = d + A`).
* `hitTime`: a hit time of the transition (chosen by `Classical.epsilon`, like `hitSpeed`).
* `tractorTransition`: `G i j w = M(F y_j)⁻¹ · P(y_i, k_i, τ) · M(F y_i)` with the hit time `τ`
  (`y_i = hitBase (e i) w`, `k_i = canonDir F (e i) w`, `y_j = hitBase (e j) (φ i j w)`).
* `tractorChartForm`, `tractorI`, `tractorY`, `tractorT`: the chartwise constant `H, I, Y, T` of
  `IsCanonicalRayOf` (frame components).
* `tractorFrameVec F P x k τ y l = M(F y)⁻¹ · P(x, k, τ) · e_l` (the coordinate tractor basis vector at
  `x` transported to time `τ` and read in the frame `(1, F(y), 1)`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

/-- The coordinate tractor form `σρ' + ρσ' + m(μ, μ')` for the metric matrix `m`. -/
def trFormAt (m : Matrix Index Index ℂ) (u u' : Fin 6 → ℂ) : ℂ :=
  u 0 * u' 5 + u 5 * u' 0 + metricPair m (trMu u) (trMu u')

/-- The Gram matrix of `trFormAt m` in the standard basis. -/
def trFormMatAt (m : Matrix Index Index ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l l' => trFormAt m (Pi.single l 1) (Pi.single l' 1)

/-- The tractor `I = (1, 0, -Λ/6)`. -/
def trI (Λ : ℂ) : Fin 6 → ℂ := trVec 1 0 (-Λ / 6)

/-- The tractor `X = (0, 0, 1)`. -/
def trX : Fin 6 → ℂ := trVec 0 0 1

/-- The tractor `θ(v) = (0, v, 0)`. -/
def trTheta (v : Point) : Fin 6 → ℂ := trVec 0 v 0

/-- The matrix of `u ↦ trFrame F u`. -/
def trFrameMat (F : Matrix Index Index ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l l' => trFrame F (Pi.single l' 1) l

/-- The connection matrix of the canonical tractor connection in coordinate components, as linear
forms in the direction: `v ↦ Σ_a v^a · trConn Λ g y e_a e_k l`. -/
def trConnCLM (Λ : ℂ) (g : MetricField) (y : Point) (l k : Fin 6) : Point →L[ℂ] ℂ :=
  ∑ a : Index, trConn Λ g y (Pi.single a 1) (Pi.single k 1) l •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a

/-- A hit time of the null geodesic of `w` (chart `i`) at `φ i j w` (chosen by `Classical.epsilon`). -/
def hitTime {ι : Type} (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Tm : ℝ) (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    ι → ι → (Fin 5 → ℂ) → ℂ :=
  fun i j w => Classical.epsilon fun τ : ℂ => ∃ s : ℂ,
    canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ

/-- The tractor transition `G i j w = M(F y_j)⁻¹ · P(y_i, k_i, τ) · M(F y_i)`. -/
def tractorTransition {ι : Type} (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (Tm : ℝ) (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j w => (trFrameMat (F (hitBase (e j) (φ i j w))))⁻¹ *
    P (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
    trFrameMat (F (hitBase (e i) w))

/-- The chartwise constant quadratic form `H` (Gram matrix of `trForm`). -/
def tractorChartForm {ι : Type} : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ :=
  fun _ _ => trFormMatAt metric

/-- The chartwise constant section `I`. -/
def tractorI {ι : Type} (Λ : ℂ) : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ) := fun _ _ => trI Λ

/-- The chartwise point `Y = X` of the affine line. -/
def tractorY {ι : Type} : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ) := fun _ _ => trX

/-- The chartwise generator `T = θ(λ ⊗ π)` of the translation line (frame components). -/
def tractorT {ι : Type} (e : ι ≃ Bool × Bool) : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ) :=
  fun i w => trTheta (nullDir (e i) (hitDir w))

/-- The coordinate tractor basis vector `e_l` at `x` transported along `γ x k` to time `τ`, read in
the frame `(1, F(y), 1)`. -/
def tractorFrameVec (F : Point → Matrix Index Index ℂ)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (x k : Point) (τ : ℂ) (y : Point)
    (l : Fin 6) : Fin 6 → ℂ :=
  (trFrameMat (F y))⁻¹.mulVec ((P x k τ).mulVec (Pi.single l 1))

end ProjectiveTwistorEinsteinGerms.Cards
