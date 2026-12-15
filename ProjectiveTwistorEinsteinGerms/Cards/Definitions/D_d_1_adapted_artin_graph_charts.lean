module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_analytic_sections
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_overlap_data
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_germ_center

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

noncomputable section

open Filter
open scoped TensorProduct Topology

variable {X E ι κ : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Fintype κ] [DecidableEq κ]

/-- Adapted open charts of a smooth embedded central submanifold. The ambient atlas
is on the actual topological space, and the central equations are the zero normal
coordinates. The chosen opens may refine the chart sources. -/
structure D1AdaptedGraphCharts (H : D1AnalyticAtlas X (E × (κ → ℂ)) ι) (Q : Set X) where
  patch : ι → Set X
  isOpen : ∀ i, IsOpen (patch i)
  inChart : ∀ i, patch i ⊆ (H.chart i).source
  cover : ∀ x ∈ Q, ∃ i, x ∈ patch i
  central : ∀ (i : ι) (x : patch i), x.1 ∈ Q ↔ (H.chart i x.1).2 = 0

variable {H : D1AnalyticAtlas X (E × (κ → ℂ)) ι} {Q : Set X}

def d1_adaptedGraphPoint (i : ι) (x : X) : D1AnalyticGraphPoint where
  BaseSpace := E
  Indices := κ
  point := (H.chart i x).1
  graph := fun _ => 0
  analytic := analyticAt_const

/-- Change a chart germ center along the equality of its coordinates. -/
def d1_chartCenterEquiv {x y : E × (κ → ℂ)} (e : x = y) :
    D1AnalyticGerm x ≃ₐ[ℂ] D1AnalyticGerm y := by
  subst y
  exact AlgEquiv.refl

def d1_adaptedStalkEquiv (P : D1AdaptedGraphCharts H Q) (i : ι) (x : P.patch i) (hx : x.1 ∈ Q) :
    H.Stalk x.1 ≃ₐ[ℂ] (d1_adaptedGraphPoint (H := H) i x.1).Ambient :=
  (H.chartEquiv i (P.inChart i x.property)).trans <|
    d1_chartCenterEquiv (Prod.ext rfl ((P.central i x).mp hx))

variable (A : Type) [CommRing A] [Algebra ℂ A]

def d1_artinChartEquiv (i : ι) (x : X) (hx : x ∈ (H.chart i).source) :
    H.ArtinStalk A x ≃ₐ[A] D1ArtinAnalyticChart A (H.chart i x) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (H.chartEquiv i hx)

def d1_adaptedArtinStalkEquiv (P : D1AdaptedGraphCharts H Q)
    (i : ι) (x : P.patch i) (hx : x.1 ∈ Q) :
    H.ArtinStalk A x.1 ≃ₐ[A] A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x.1).Ambient :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (d1_adaptedStalkEquiv P i x hx)

/-- Corrected analytic graphs and their actual local equations. The section giving
each equation is defined on the ambient open patch. Its reduction has the central
normal-coordinate value. At a central point its germ is the corresponding shifted
normal coordinate of the corrected graph. -/
structure D1ArtinGraphPatch (P : D1AdaptedGraphCharts H Q) (residue : A →ₐ[ℂ] ℂ) where
  graph : ∀ (i : ι) (x : P.patch i), x.1 ∈ Q →
    D1ArtinGraphLocal A residue (d1_adaptedGraphPoint (H := H) i x.1)
  equation : ∀ i, κ → H.ArtinSections A (P.isOpen i)
  germ_equation : ∀ (i : ι) (x : P.patch i) (hx : x.1 ∈ Q) (k : κ),
    let C := d1_adaptedGraphPoint (H := H) i x.1
    d1_adaptedArtinStalkEquiv A P i x hx ((equation i k).val x) =
      d1_artinGraph_normal A C.graph C.analytic k -
        d1_artinGraph_parameters A C.point (C.graph C.point) ((graph i x hx).normalValues k)
  central_value : ∀ (i : ι) (x : P.patch i) (k : κ),
    d1_analyticGerm_center (H.chart i x.1)
        (d1_chart_augmentation residue
          (d1_artinChartEquiv A i x.1 (P.inChart i x.property) ((equation i k).val x))) =
      (H.chart i x.1).2 k

end

end ProjectiveTwistorEinsteinGerms.Cards
