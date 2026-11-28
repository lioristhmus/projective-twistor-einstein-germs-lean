module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

/-!
# The canonical ray geometry of a marked Einstein germ (Proposition 4.2, manuscript 534–601)

`IsCanonicalRayOf Λ g S` says that the ray tuple `S` is the canonical ray geometry of the metric
germ `g`, built in the given (marked) coordinates of `g` by explicit formulas. The free choices
are the identification `e` of the chart names with `Bool × Bool`, the radii and buffers
`ρ₀ r r₁ K Tm` (subject to the inequalities stated in the predicate),
the chart in which each sky point is represented, and the values of the components outside the
chart domains, overlaps and the sky ball (which no predicate of `𝔖_Λ` reads). The metric is read
only on the ball of radius `ρ₀` (frame and Hilbert form on the chart ball of radius `r`,
Christoffel symbols along geodesic segments from the chart ball, which stay in the ball of
radius `ρ₀`). Ingredients:

* `F`: the radially parallel `g`-orthonormal frame with `F 0 = 1` (`IsRadialFrameOn`);
* `γ x k t`: the geodesic flow of `g` (initial point `x`, initial velocity `k`, complex affine
  time `t`), jointly holomorphic on `‖x‖ < ρ₀`, `‖k‖ < K`, `‖t‖ < Tm`;
* the null directions `F(x)(λ ⊗ π)`, with `λ = (1, ζ)` (north) or `(ζ, 1)` (south) in `S` and
  `π` likewise in `S'` (`nullDir`; the component `(â, b̂)` of `λ ⊗ π` is `1`);
* the hit chart `(a, b)` (`ι ≃ Bool × Bool`): a point `w ∈ ℂ⁵` is the null geodesic through the
  point `y = hitBase (a, b) w` of the hyperplane `{y^{(â,b̂)} = 0}` with direction
  `F(y)(λ_a(w₃) ⊗ π_b(w₄))` (manuscript 581: the hit on `b(x) = 0` with `b(k) = 1`);
* transitions: the hit on the next hyperplane along the same geodesic within the time buffer
  `‖τ‖ < Tm` (581, 594); the velocity there is `c⁻¹` times the chart direction, which gives the
  contact line transitions `c`;
* the contact form: the Hilbert form `α(δw) = g_y(k, δy)` (559–579, 596 in chart form);
* the skies (for `‖x‖ < r₁`): `Q x a b z` is the hit, in some chart, of the null geodesic from `x` with direction
  `F(x)(λ ⊗ π)`, the point of `ℙ¹ × ℙ¹` read in its chart with coordinates of norm `≤ 1`
  (596: directions at one point form `ℙ(S) × ℙ(S')`);
* the bundle: the canonical tractor bundle `ℂ ⊕ TM ⊕ ℂ` evaluated at the hit point, in the frame
  `(1, F(y), 1)`; `H = σρ' + ρσ' + η(μ, μ')`, `I = (1, 0, -Λ/6)`, `X = (0, 0, 1)` with the affine
  line `X + t θ(k)`, `θ(k) = (0, k, 0)` (534–546, 601); transitions are tractor parallel
  transport `P` along the same geodesic segment (600), with the connection
  `D_v(σ, μ, ρ) = (vσ - g(v, μ), ∇_v μ + ((Λ/6)σ + ρ) v, vρ - (Λ/6) g(v, μ))` (538).

Tractor vectors are `Fin 6 → ℂ`: index `0` is `σ`, `5` is `ρ`, `1 + 2p₁ + p₂` is `μ^{(p₁,p₂)}`.
Whether the result is an object of `𝔖_Λ` (atlas, Hausdorff, contact, complete skies, normality)
is the content of Proposition 4.2, not part of this definition.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The spin index whose component is `1` in the chart `a` of `ℙ¹`
(north `(1, ζ)`: `0`; south `(ζ, 1)`: `1`). -/
def p1Hat (a : Bool) : SpinIndex := if a then 1 else 0

/-- The other spin index. -/
def p1Other (a : Bool) : SpinIndex := if a then 0 else 1

/-- The spinor `(1, ζ)` (north, `a = false`) or `(ζ, 1)` (south, `a = true`). -/
def p1Spinor (a : Bool) (ζ : ℂ) : SpinIndex → ℂ := fun s => if s = p1Hat a then 1 else ζ

/-- The marked null vector `λ_a(z₁) ⊗ π_b(z₂)` of the chart `(a, b)` of `ℙ(S) × ℙ(S')`. -/
def nullDir (c : Bool × Bool) (z : ℂ × ℂ) : Point :=
  fun p => p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2

/-- The point of the hyperplane `{y^{(â,b̂)} = 0}` with free coordinates `w₀, w₁, w₂`. -/
def hitBase (c : Bool × Bool) (w : Fin 5 → ℂ) : Point := fun p =>
  if p = (p1Hat c.1, p1Hat c.2) then 0
  else if p = (p1Other c.1, p1Hat c.2) then w 0
  else if p = (p1Hat c.1, p1Other c.2) then w 1
  else w 2

/-- The direction coordinates `(w₃, w₄)` of a hit chart point. -/
def hitDir (w : Fin 5 → ℂ) : ℂ × ℂ := (w 3, w 4)

/-- The null direction `F(y)(λ ⊗ π)` of the hit chart point `w` of the chart `c`. -/
def canonDir (F : Point → Matrix Index Index ℂ) (c : Bool × Bool) (w : Fin 5 → ℂ) : Point :=
  (F (hitBase c w)).mulVec (nullDir c (hitDir w))

/-- The hit chart domain: base point in the ball of radius `r`, direction coordinates of norm
`< 2`. -/
def canonChart (r : ℝ) (c : Bool × Bool) : Set (Fin 5 → ℂ) :=
  {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 2 ∧ ‖w 4‖ < 2}

/-- The chart of `ℙ¹` in which the point `(a, ζ)` has coordinate of norm `≤ 1`. -/
def p1Normal (a : Bool) (ζ : ℂ) : Bool × ℂ := if ‖ζ‖ ≤ 1 then (a, ζ) else (!a, ζ⁻¹)

/-- The bilinear form `uᵀ m v` of a matrix on `Point`. -/
def metricPair (m : Matrix Index Index ℂ) (u v : Point) : ℂ := dotProduct u (m.mulVec v)

/-- `Γ_x(v, μ)^m = Σ Γ^m_{ab}(x) v^a μ^b` (Christoffel symbols of `g`). -/
def christoffelAction (g : MetricField) (x v μ : Point) : Point := fun m =>
  ∑ a : Index, ∑ b : Index,
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m *
      v a * μ b

/-- The tractor slot of the tangent component `μ^p`. -/
def trIdx (p : Index) : Fin 6 :=
  ⟨1 + 2 * p.1.val + p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩

/-- The tangent index of a tractor slot (meaningful for the slots `1, …, 4`). -/
def trUnIdx (l : Fin 6) : Index :=
  (⟨(l.val - 1) / 2 % 2, Nat.mod_lt _ (by decide)⟩, ⟨(l.val - 1) % 2, Nat.mod_lt _ (by decide)⟩)

/-- The tangent part `μ` of a tractor vector. -/
def trMu (u : Fin 6 → ℂ) : Point := fun p => u (trIdx p)

/-- The tractor vector `(σ, μ, ρ)`. -/
def trVec (σ : ℂ) (μ : Point) (ρ : ℂ) : Fin 6 → ℂ :=
  fun l => if l = 0 then σ else if l = 5 then ρ else μ (trUnIdx l)

/-- Frame components (frame `(1, F, 1)`) to coordinate components. -/
def trFrame (F : Matrix Index Index ℂ) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  trVec (u 0) (F.mulVec (trMu u)) (u 5)

/-- The canonical tractor form in frame components: `σρ' + ρσ' + η(μ, μ')`. -/
def trForm (u u' : Fin 6 → ℂ) : ℂ :=
  u 0 * u' 5 + u 5 * u' 0 + metricPair FixedTangent.metric (trMu u) (trMu u')

/-- The zeroth-order part of the canonical tractor connection in coordinate components:
`D_v u = v(u) + trConn Λ g x v u`, with
`trConn (σ, μ, ρ) = (-g(v, μ), Γ(v, μ) + ((Λ/6)σ + ρ) v, -(Λ/6) g(v, μ))` (manuscript 538). -/
def trConn (Λ : ℂ) (g : MetricField) (x v : Point) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  trVec (-metricPair (g x) v (trMu u))
    (christoffelAction g x v (trMu u) + ((Λ / 6) * u 0 + u 5) • v)
    (-(Λ / 6) * metricPair (g x) v (trMu u))

/-- The flow domain `‖x‖ < ρ₀`, `‖k‖ < K`, `‖t‖ < Tm`. -/
def flowDom (ρ₀ K Tm : ℝ) : Set (Point × Point × ℂ) :=
  {q | ‖q.1‖ < ρ₀ ∧ ‖q.2.1‖ < K ∧ ‖q.2.2‖ < Tm}

/-- `γ` is the geodesic flow of `g` on the flow domain: jointly holomorphic, `γ x k 0 = x`,
`γ' (0) = k`, and `γ'' + Γ(γ', γ') = 0`. -/
def IsGeodesicFlowOn (g : MetricField) (ρ₀ K Tm : ℝ) (γ : Point → Point → ℂ → Point) : Prop :=
  DifferentiableOn ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom ρ₀ K Tm) ∧
  ∀ x k : Point, ‖x‖ < ρ₀ → ‖k‖ < K →
    γ x k 0 = x ∧ deriv (γ x k) 0 = k ∧
    ∀ t : ℂ, ‖t‖ < Tm →
      HasDerivAt (deriv (γ x k))
        (-christoffelAction g (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t)) t

/-- `P x k t` is the tractor parallel transport (coordinate components) along `γ x k` from time
`0` to time `t`: `P x k 0 = 1` and `∂_t (P u) = -trConn(γ, γ', P u)`. -/
def IsTractorTransportOn (Λ : ℂ) (g : MetricField) (ρ₀ K Tm : ℝ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) :
    Prop :=
  (∀ l m, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P q.1 q.2.1 q.2.2 l m)
    (flowDom ρ₀ K Tm)) ∧
  ∀ x k : Point, ‖x‖ < ρ₀ → ‖k‖ < K →
    P x k 0 = 1 ∧
    ∀ t : ℂ, ‖t‖ < Tm → ∀ u : Fin 6 → ℂ,
      HasDerivAt (fun s => (P x k s).mulVec u)
        (-trConn Λ g (γ x k t) (deriv (γ x k) t) ((P x k t).mulVec u)) t

/-- The geodesic `γ x k` hits the hit chart point `w` of the chart `c` at time `τ` (within the
buffer), with velocity `s` times the chart direction there. -/
def canonHitAt (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (Tm : ℝ)
    (x k : Point) (c : Bool × Bool) (w : Fin 5 → ℂ) (s τ : ℂ) : Prop :=
  ‖τ‖ < Tm ∧ γ x k τ = hitBase c w ∧ deriv (γ x k) τ = s • canonDir F c w

/-- `S` is the canonical ray geometry of the metric germ `g` at the numerical `Λ`.
Constants: chart balls of radius `r`, skies over the smaller ball of radius `r₁` with
`5 r₁ ≤ r` (a ray through `‖x‖ < r₁` whose direction has chart coordinates of norm `< 2` hits
that chart's hyperplane inside the ball of radius `5 r₁`), time buffer `Tm ≥ 3 r` (a hit between
two points of the chart ball takes time `< 2 r` in the flat case; the extra `r` is a margin for
curved metrics), the geodesic flow and the tractor transport are required only from base points
of the chart ball (`‖x‖ < r`, `‖k‖ < K`, `‖t‖ < Tm`), and these geodesic segments stay in the
ball of radius `ρ₀` where `g⁻¹` is read (the frame `F` is read on the chart ball). Hits are
unique (this fixes `φ`, the time `τ`, `c` and `G` on overlaps). The representative `g` is
analytic, symmetric and nondegenerate on the whole ball of radius `ρ₀`, so that the Christoffel symbols read
along the geodesic segments are the true ones (no default value of the matrix inverse). -/
def IsCanonicalRayOf {ι : Type} (Λ : ℂ) (g : MetricField) (S : RayTuple ι) : Prop :=
  match S with
  | (U, O, φ, α, c, Q, G, H, I, Y, T) =>
    ∃ (e : ι ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
      (ρ₀ r r₁ K Tm : ℝ),
      0 < r₁ ∧ 5 * r₁ ≤ r ∧ 3 * r ≤ Tm ∧ r < ρ₀ ∧ 0 < K ∧
      (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) ∧
      IsRadialFrameOn g r F ∧ IsGeodesicFlowOn g r K Tm γ ∧
      IsTractorTransportOn Λ g r K Tm γ P ∧
      (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F y).mulVec (nullDir d z)‖ < K) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀) ∧
      (∀ i, U i = canonChart r (e i)) ∧
      (∀ i j, O i j = {w | w ∈ U i ∧ ∃ w' ∈ U j, ∃ s τ : ℂ,
        canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) w' s τ}) ∧
      (∀ i j, ∀ w ∈ O i j, φ i j w ∈ U j ∧ ∃ τ : ℂ,
        canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
          (c i j w)⁻¹ τ ∧
        (∀ (w' : Fin 5 → ℂ) (s' τ' : ℂ), w' ∈ U j →
          canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) w' s' τ' →
            w' = φ i j w ∧ τ' = τ) ∧
        ∀ u : Fin 6 → ℂ, trFrame (F (hitBase (e j) (φ i j w))) ((G i j w).mulVec u) =
          (P (hitBase (e i) w) (canonDir F (e i) w) τ).mulVec
            (trFrame (F (hitBase (e i) w)) u)) ∧
      (∀ i, ∀ w ∈ U i, ∀ δ : Fin 5 → ℂ,
        α i w δ = metricPair (g (hitBase (e i) w)) (canonDir F (e i) w) (hitBase (e i) δ)) ∧
      (∀ i w (u u' : Fin 6 → ℂ), bundleForm (H i w) u u' = trForm u u') ∧
      (∀ i w, I i w = trVec 1 0 (-Λ / 6) ∧ Y i w = trVec 0 0 1 ∧
        T i w = trVec 0 (nullDir (e i) (hitDir w)) 0) ∧
      (∀ x : Point, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ),
        (Q x a b z).2 ∈ U (Q x a b z).1 ∧ ∃ s τ : ℂ, s ≠ 0 ∧
          canonHitAt F γ Tm x
            ((F x).mulVec (nullDir ((p1Normal a z.1).1, (p1Normal b z.2).1)
              ((p1Normal a z.1).2, (p1Normal b z.2).2)))
            (e (Q x a b z).1) (Q x a b z).2 s τ)

end ProjectiveTwistorEinsteinGerms.Cards
