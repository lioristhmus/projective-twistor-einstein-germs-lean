module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

/-!
# The hit chart atlas of the canonical ray geometry (Proposition 4.2, manuscript 581–594)

The data of `IsCanonicalRayOf` that make up the holomorphic atlas of the space of null
geodesics, as explicit formulas.

* `IsHitFlowData g F γ ρ₀ R K T`: the frame `F` and the geodesic flow `γ` with the bounds
  produced by `T_4_2_geodesic_hit_data` (at the chart radius `R` and the time buffer `T`):
  `g` analytic, symmetric and nondegenerate on the ball of radius `ρ₀ > R`; `F` a radial
  orthonormal frame on the ball of radius `R` whose entries and inverse entries are within
  `1/100` of the identity; `γ` the geodesic flow, jointly analytic on `‖x‖ < R`, `‖k‖ < K`,
  `‖t‖ < T` (`3R ≤ T`), staying in the ball of radius `ρ₀`, with velocity within `1/100` of
  the initial velocity and `g(γ', γ')` conserved; chart directions have norm `< K`; and
  `t ↦ (γ x k t)^p` is injective on the time disc when `‖k^p‖ > 1/50`.
* `hitOverlap F γ Tm r c d`: the overlap of the hit chart `c` with the hit chart `d`, exactly the
  set `O` of `IsCanonicalRayOf` (its conjunct `∀ i j, O i j = …`): points of the chart `c` whose
  null geodesic hits
  a point of the chart `d` within the time buffer `‖τ‖ < Tm`, with velocity proportional to the
  chart direction there.
* `IsHitTransition F γ Tm r e φ`: the transition `φ i j` sends a point of the overlap to the hit
  point, and that hit is the only one in the chart `j` within the buffer (the part about `φ i j`
  of the conjunct of `IsCanonicalRayOf` on the transitions; the velocity factor `s` is
  `(c i j w)⁻¹` there).
* `hitTransition F γ Tm r e`: a choice of the hit point (`Classical.epsilon`); on the overlap it
  is the hit point whenever hits are unique.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-- Frame and geodesic flow data for the hit chart atlas (the output of
`T_4_2_geodesic_hit_data` at radius `R` and time buffer `T`). -/
def IsHitFlowData (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T : ℝ) : Prop :=
  0 < R ∧ 3 * R ≤ T ∧ R < ρ₀ ∧ 0 < K ∧
  (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
    (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) ∧
  IsRadialFrameOn g R F ∧ IsGeodesicFlowOn g R K T γ ∧
  (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
    ‖(F y).mulVec (nullDir d z)‖ < K) ∧
  (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀) ∧
  AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) ∧
  (∀ y : Point, ‖y‖ < R → ∀ a b : Index,
    ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
    ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100) ∧
  (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
    ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
    metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k) ∧
  (∀ (p : Index) (x k : Point), ‖x‖ < R → ‖k‖ < K → 1 / 50 < ‖k p‖ →
    ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → γ x k t p = γ x k t' p → t = t')

/-- The overlap of the hit chart `c` with the hit chart `d` (the conjunct `∀ i j, O i j = …` of
`IsCanonicalRayOf`). -/
def hitOverlap (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Tm r : ℝ) (c d : Bool × Bool) : Set (Fin 5 → ℂ) :=
  {w | w ∈ canonChart r c ∧ ∃ w' ∈ canonChart r d, ∃ s τ : ℂ,
    canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w' s τ}

/-- `φ i j` sends a point of the overlap to its unique hit point in the chart `j` (the part about
`φ i j` of the conjunct of `IsCanonicalRayOf` on the transitions). -/
def IsHitTransition {ι : Type} (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Tm r : ℝ) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) : Prop :=
  ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), φ i j w ∈ canonChart r (e j) ∧
    ∃ s τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ ∧
      ∀ (w' : Fin 5 → ℂ) (s' τ' : ℂ), w' ∈ canonChart r (e j) →
        canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) w' s' τ' →
          w' = φ i j w ∧ τ' = τ

/-- The hit transition: a hit point in the chart `j` of the null geodesic of the point `w` of
the chart `i`, within the buffer (chosen by `Classical.epsilon`; any point if there is none). -/
def hitTransition {ι : Type} (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Tm r : ℝ) (e : ι ≃ Bool × Bool) :
    ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
  fun i j w => Classical.epsilon fun w' : Fin 5 → ℂ => w' ∈ canonChart r (e j) ∧
    ∃ s τ : ℂ, canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) w' s τ

end ProjectiveTwistorEinsteinGerms.Cards
