module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped BigOperators Topology

/-- The actual four-dimensional Schouten tensor in the coordinate metric. -/
def normalSchouten (g : MetricField) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (WaveMetricGeometry.schouten g (ordinaryMetricInverse g) x)

/-- The Schouten tensor with its first index raised. -/
def normalSchoutenSharp (g : MetricField) (x : Point) : Matrix Index Index ℂ :=
  (g x)⁻¹ * normalSchouten g x

/-- The Schouten trace, which is the scalar curvature divided by six. -/
def normalSchoutenTrace (g : MetricField) (x : Point) : ℂ :=
  ∑ i : Index, normalSchoutenSharp g x i i

/-- The contravariant gradient of the scalar component in the metric splitting. -/
def normalGradient (g : MetricField) (s : Point → ℂ) (x : Point) : Point :=
  (g x)⁻¹.mulVec (fun i => fderiv ℂ s x (Pi.single i 1))

/-- The coordinate Levi-Civita derivative of a vector field. -/
def normalCovariantDerivative (g : MetricField) (V : Point → Point) (x v : Point) : Point :=
  fderiv ℂ V x v + christoffelAction g x v (V x)

/-- The Laplace-Beltrami operator, as the divergence of the gradient. -/
def normalLaplacian (g : MetricField) (s : Point → ℂ) (x : Point) : ℂ :=
  ∑ i : Index, normalCovariantDerivative g (normalGradient g s) x (Pi.single i 1) i

/-- The normal standard-tractor derivative in a general auxiliary metric.
The middle slot is a tangent vector, as in `trVec`. -/
def normalTractorD (g : MetricField) (s : Point → Fin 6 → ℂ) (x v : Point) : Fin 6 → ℂ :=
  trVec
    (fderiv ℂ (fun y => s y 0) x v - metricPair (g x) v (trMu (s x)))
    (normalCovariantDerivative g (fun y => trMu (s y)) x v +
      s x 0 • (normalSchoutenSharp g x).mulVec v + s x 5 • v)
    (fderiv ℂ (fun y => s y 5) x v - metricPair (normalSchouten g x) v (trMu (s x)))

/-- Coordinate pullback of a tractor in the pulled-back metric splitting. -/
def normalTractorCoordinatePullback (χ : Point → Point) (x : Point) (s : Fin 6 → ℂ) :
    Fin 6 → ℂ :=
  trVec (s 0) ((jacobian χ x)⁻¹.mulVec (trMu s)) (s 5)

/-- The metric with conformal factor given by the square of the density component. -/
def normalRescaledMetric (g : MetricField) (ω : Point → ℂ) : MetricField :=
  fun x => (ω x)^2 • g x

/-- The raised logarithmic derivative, defined by the unit and its derivative. -/
def normalScaleUpsilon (g : MetricField) (ω : Point → ℂ) (x : Point) : Point :=
  (ω x)⁻¹ • normalGradient g ω x

/-- The standard scale change `g ↦ ω²g` in the tangent middle-slot convention.
The entries are scalar components in the specified metric density frames. -/
def normalTractorScaleChange (g : MetricField) (ω : Point → ℂ) (x : Point)
    (s : Fin 6 → ℂ) : Fin 6 → ℂ :=
  let U := normalScaleUpsilon g ω x
  trVec (ω x * s 0) ((ω x)⁻¹ • (trMu s + s 0 • U))
    ((ω x)⁻¹ * (s 5 - metricPair (g x) U (trMu s) - (s 0 / 2) * metricPair (g x) U U))

/-- General covariance laws of the normal standard-tractor connection.
For the conformal law, see Curry and Gover, *An introduction to conformal
geometry and tractor calculus*, formulas (22), (26) and Theorem 3.10.
The coordinate law is naturality of the same formula under local coordinate
isomorphisms. The formulas apply locally to holomorphic nondegenerate complex
bilinear metrics by the coordinate identities and a local unit scale. -/
structure NormalTractorChangeLaws : Prop where
  coordinate : ∀ (χ : Point → Point) (g : MetricField) (s : Point → Fin 6 → ℂ) (x : Point),
    AnalyticAt ℂ χ x → (jacobian χ x).det ≠ 0 →
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) (χ x)) → (g (χ x)).det ≠ 0 →
    (∀ᶠ y in 𝓝 (χ x), ∀ i j, g y i j = g y j i) → AnalyticAt ℂ s (χ x) →
    ∀ v,
      normalTractorD (pullback χ g) (fun y => normalTractorCoordinatePullback χ y (s (χ y))) x v =
        normalTractorCoordinatePullback χ x (normalTractorD g s (χ x) (fderiv ℂ χ x v))
  conformal : ∀ (g : MetricField) (ω : Point → ℂ) (s : Point → Fin 6 → ℂ) (x : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
    AnalyticAt ℂ ω x → ω x ≠ 0 → AnalyticAt ℂ s x →
    ∀ v,
      normalTractorD (normalRescaledMetric g ω) (fun y => normalTractorScaleChange g ω y (s y)) x v =
        normalTractorScaleChange g ω x (normalTractorD g s x v)

/-- Transport the selected physical tractor through the same coordinate and
scale changes used for the metric. This uses the physical section and the
ordinary tractor splitting maps. -/
def selectedAuxiliaryTractor (χ : Point → Point) (g : MetricField) (ω : Point → ℂ)
    (Λ : ℂ) (x : Point) : Fin 6 → ℂ :=
  normalTractorScaleChange (pullback χ g) ω x (normalTractorCoordinatePullback χ x (trI Λ))

/-- The unweighted representative of the physical position transported by the
same splitting maps. The weight-one position in the new density frame is `trX`. -/
def transportedPhysicalPosition (χ : Point → Point) (g : MetricField) (ω : Point → ℂ)
    (x : Point) : Fin 6 → ℂ :=
  normalTractorScaleChange (pullback χ g) ω x (normalTractorCoordinatePullback χ x trX)

/-- The six components, normal parallelism, norm and both representations of
the position pairing for the same chosen Einstein section. -/
structure HasSameAuxiliaryWholeSectionAt (χ : Point → Point) (g : MetricField)
    (ω : Point → ℂ) (Λ : ℂ) (x : Point) : Prop where
  components :
    let h := normalRescaledMetric (pullback χ g) ω
    selectedAuxiliaryTractor χ g ω Λ x =
      trVec (ω x) (normalGradient h ω x)
        (-(normalLaplacian h ω x + normalSchoutenTrace h x * ω x) / 4)
  parallel : ∀ v,
    normalTractorD (normalRescaledMetric (pullback χ g) ω)
      (selectedAuxiliaryTractor χ g ω Λ) x v = 0
  norm :
    let h := normalRescaledMetric (pullback χ g) ω
    trFormAt (h x) (selectedAuxiliaryTractor χ g ω Λ x) (selectedAuxiliaryTractor χ g ω Λ x) =
      -Λ / 3
  position : transportedPhysicalPosition χ g ω x = (ω x)⁻¹ • trX
  positionPair :
    let h := normalRescaledMetric (pullback χ g) ω
    trFormAt (h x) (selectedAuxiliaryTractor χ g ω Λ x) trX = ω x
  physicalPositionPair :
    let h := normalRescaledMetric (pullback χ g) ω
    trFormAt (h x) (selectedAuxiliaryTractor χ g ω Λ x) (transportedPhysicalPosition χ g ω x) = 1

end ProjectiveTwistorEinsteinGerms.Cards
