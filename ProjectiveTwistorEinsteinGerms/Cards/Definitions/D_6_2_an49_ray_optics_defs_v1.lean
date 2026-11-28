module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an21_fundamental_v1

/-!
# Ray-normalizer and concrete optics definitions (Section 6.2, block AN49)

* `an49Gt`, `an49Ht`, `an49It`, `an49Xt`, `an49Tt`, `an49Cmp`, `an49RayNormalizer`,
  `AN49RayObjectRemaining`, `AN49OpticalComponent`
* `an49HypHitTime`, `an49Fu`, `AN49PointBundle`

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1278.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-! ### AN19RayObjectRemaining counterparts -/

def an49Gt {k : ℕ} (W : CartanGenerationWitness k)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) :
    GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ :=
  fun p ε i j z =>
    (W.ray p ε).2.2.2.2.2.2.1 i j (storedMoser (an49WithOptics (Yd p ε) (opt p ε)) i false z)

def an49Ht {k : ℕ} (W : CartanGenerationWitness k)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) :
    GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ :=
  fun p ε i z =>
    (W.ray p ε).2.2.2.2.2.2.2.1 i (storedMoser (an49WithOptics (Yd p ε) (opt p ε)) i false z)

def an49It {k : ℕ} (W : CartanGenerationWitness k)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) :
    GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ) :=
  fun p ε i z =>
    (W.ray p ε).2.2.2.2.2.2.2.2.1 i (storedMoser (an49WithOptics (Yd p ε) (opt p ε)) i false z)

def an49Xt {k : ℕ} (W : CartanGenerationWitness k)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) :
    GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ) :=
  fun p ε i z =>
    (W.ray p ε).2.2.2.2.2.2.2.2.2.1 i (storedMoser (an49WithOptics (Yd p ε) (opt p ε)) i false z)

def an49Tt {k : ℕ} (W : CartanGenerationWitness k)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) :
    GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ) :=
  fun p ε i z =>
    (W.ray p ε).2.2.2.2.2.2.2.2.2.2 i (storedMoser (an49WithOptics (Yd p ε) (opt p ε)) i false z)

def an49Cmp {k : ℕ} (D : GenerationDomains) (W : CartanGenerationWitness k)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) :
    GenerationParam k → ℂ → RayHom K5Chart K5Chart :=
  fun p ε => an49Comparison D (an49WithOptics (Yd p ε) (opt p ε)) (W.ray p ε).2.2.2.2.2.2.1

def an49RayNormalizer {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (N : Set (GenerationParam k)) (D : GenerationDomains)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ) :
    AnalyticGenerationNormalization k :=
  an49Normalizer P W N D Yd opt bound (an49Gt W Yd opt) (an49Ht W Yd opt) (an49It W Yd opt)
    (an49Xt W Yd opt) (an49Tt W Yd opt) (an49Cmp D W Yd opt)

def AN49RayObjectRemaining {k : ℕ} (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    IsRayObjectT (ε * a.label p) (B.ray p ε) ∧
    IsRayComparisonT (B.ray p ε) (W.ray p ε) (B.comparison p ε) ∧
    (RayHom.base (B.comparison p ε)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p ε) true

/-- Optical stored components (matching `AN22OpticalComponent`). -/
def AN49OpticalComponent : StoredRayComponent → Prop
  | .cauchy _ _ | .hit _ _ _ | .hitTime _ _ | .optical _ _ _ _ _ | .affine _ _ _ => True
  | _ => False

/-! ### Concrete hyperplane hit time, fundamental matrix, and point bundle -/

/-- The hyperplane hit time (definitionally equal to `an29HypHitTime` and `an48HypHitTime`). -/
def an49HypHitTime (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ : ℝ) (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (z : P9Pt) : ℂ :=
  an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z))
    (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay e F γ Y i z s (p1Hat (e j).1, p1Hat (e j).2) = 0)

/-- The concrete fundamental matrix (definitionally equal to `an31Fu`, `an47Fu`, `an48Fu`). -/
def an49Fu (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρX : ℝ) (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt) :
    ℂ → P57Matrix ℂ :=
  an21Fund (fun s => Y (.density false) (an20Ray e F γ Y ρX i z s))
    (fun s => an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y i z)) ρX
      (s / an20ChartUnit Y i z))
    (an20ChartUnit Y i z)

/-- Counterpart of `AN39PointBundle`. -/
def AN49PointBundle {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (p : GenerationParam k) (ε : ℂ)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (g : MetricField) (ρX ρ δ₁ : ℝ) (i j : K5Chart)
    (z : P9Pt) : Prop :=
  ∃ (A Bb : Bool) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (M : ℂ → Fin 2 → Fin 2 → ℂ),
    P.physicalChart i = (!A, !Bb) ∧
    IsTangentSkyGraph O₀ φ₀ (generationRayForms (W.ray p ε)) Q₀ i
      (storedMoser (B.Y p ε) i false z) (!A) (!Bb)
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z) w₀ e₀ f₀
      (Metric.ball (0 : ℂ) (4 * δ₁)) M ∧
    (∀ s ∈ Metric.ball (0 : ℂ) (4 * δ₁), opticalPotential M s = 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) ρX, AnalyticAt ℂ (fun s => (B.Y p ε) (.density false)
      (storedEval (B.Y p ε) false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s))) t) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) ρX, ‖an20Rate (B.Y p ε)
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z) t - 1‖ ≤
        1 / 2) ∧
    (B.Y p ε) (.moserMultiplier i false) z ≠ 0 ∧
    IsOpen (B.D.chart i) ∧
    AnalyticAt ℂ (storedMoser (B.Y p ε) i false) z ∧
    AnalyticAt ℂ (storedMoser (B.Y p ε) i true) (storedMoser (B.Y p ε) i false z) ∧
    DifferentiableAt ℂ (fun z' : P9Pt => (B.Y p ε) (.moserMultiplier i false) z') z ∧
    DifferentiableAt ℂ (generationRayForms (W.ray p ε) i) (storedMoser (B.Y p ε) i false z) ∧
    DifferentiableOn ℂ w₀ (Metric.ball (0 : ℂ) (4 * δ₁)) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁), ‖(w₀ t).1‖ < 5 / 4 ∧ ‖(w₀ t).2‖ < 5 / 4) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
      ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z t‖ <
        W.chartRadius / 5) ∧
    DifferentiableOn ℂ (X i z) (Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁)) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁),
      storedEval (B.Y p ε) true (X i z u) =
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z
        (an20ClockInv1 (fun t => ((B.Y p ε) (.density false) (storedEval (B.Y p ε) false
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z t))) ^ 2) ρX
          (u / an20ChartUnit (B.Y p ε) i z))) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁), ∀ v : MPt,
      metricPair (generationAuxMetric (B.Y p ε) g (X i z t)) (deriv (X i z) t) v =
        skyKod (launchConjugateTransition (B.Y p ε) φ₀) (fun _ z' => k5AlphaCLM z')
          (an49MixSky B.D.pointRadius (launchPulledSky (B.Y p ε) Q₀)
            (an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀))
          (X i z t) v A Bb
          (-w₀ (an20ClockInv1 (fun t' => ((B.Y p ε) (.density false) (storedEval (B.Y p ε) false
            (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z t'))) ^ 2) ρX
            (t / an20ChartUnit (B.Y p ε) i z)))
          i) ∧
    an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z 0 =
      hitBase (P.physicalChart i) (storedMoser (B.Y p ε) i false z) ∧
    storedEval (B.Y p ε) true (storedEval (B.Y p ε) false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z 0)) =
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z 0 ∧
    (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
      Metric.ball (0 : ℂ) (5 / 4 * δ₁) ∧
    an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) =
      hitBase (P.physicalChart j)
        (storedMoser (B.Y p ε) j false (launchConjugateTransition (B.Y p ε) φ₀ i j z)) ∧
    storedEval (B.Y p ε) true (storedEval (B.Y p ε) false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0))) =
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∧
    DifferentiableOn ℂ (an20Rate (B.Y p ε) (an20PhysRay P.physicalChart (W.frame p ε)
      (W.geodesic p ε) (B.Y p ε) j (launchConjugateTransition (B.Y p ε) φ₀ i j z)))
      (Metric.ball (0 : ℂ) ρX) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) ρX, ‖an20Rate (B.Y p ε) (an20PhysRay P.physicalChart
      (W.frame p ε) (W.geodesic p ε) (B.Y p ε) j
      (launchConjugateTransition (B.Y p ε) φ₀ i j z)) t - 1‖ ≤ 1 / 2) ∧
    (B.Y p ε) (.moserMultiplier j false) (launchConjugateTransition (B.Y p ε) φ₀ i j z) ≠ 0 ∧
    an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) j
        (launchConjugateTransition (B.Y p ε) φ₀ i j z) 0 =
      hitBase (P.physicalChart j)
        (storedMoser (B.Y p ε) j false (launchConjugateTransition (B.Y p ε) φ₀ i j z)) ∧
    storedEval (B.Y p ε) true (storedEval (B.Y p ε) false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) j
        (launchConjugateTransition (B.Y p ε) φ₀ i j z) 0)) =
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) j
        (launchConjugateTransition (B.Y p ε) φ₀ i j z) 0 ∧
    (‖storedEval (B.Y p ε) false
        (hitBase (P.physicalChart i) (storedMoser (B.Y p ε) i false z))‖ <
        B.D.pointRadius / 2 →
      ‖storedEval (B.Y p ε) false (hitBase (P.physicalChart j)
          (storedMoser (B.Y p ε) j false (launchConjugateTransition (B.Y p ε) φ₀ i j z)))‖ <
        B.D.pointRadius / 2 →
      ∃ U' : Set ℂ, IsOpen U' ∧ Convex ℝ U' ∧ (0 : ℂ) ∈ U' ∧ τ i j z ∈ U' ∧
        ∀ u ∈ U', X i z u ∈ Metric.ball (0 : MPt) B.D.pointRadius)

end ProjectiveTwistorEinsteinGerms.Cards
