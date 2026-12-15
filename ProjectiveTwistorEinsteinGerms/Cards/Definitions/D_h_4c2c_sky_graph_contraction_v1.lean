module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The displacement from the initial graph at the same passive parameter. -/
def h4ContractionDisplacementV1 {E : Type} (f : ℂ × E × H3ModQ → ℂ) :
    ℂ × E × H3ModQ → ℂ :=
  fun x => f x - f (0, x.2)

/-- The angular derivative in one of the actual two graph coordinates. -/
def h4ContractionAngularV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × E × H3ModQ → ℂ) (i : Fin 2) : ℂ × E × H3ModQ → ℂ :=
  fun x => fderiv ℂ f x (0, 0, Pi.single i 1)

/-- Differentiation in the contraction time, leaving passive variables and angles fixed. -/
def h4ContractionSpeedV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × E × H3ModQ → ℂ) : ℂ × E × H3ModQ → ℂ :=
  fun x => fderiv ℂ f x (1, 0, 0)

/-- Signed cotangent lift of the displacement. Sign +1 is the phase of the
pullback from the moving graph to the reference graph. -/
def h4ContractionPhaseV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E) (pt : F1PhasePt) : F1PhasePt :=
  let g := h4ContractionDisplacementV1 f
  let x := (a, μ, h3BaseQ pt)
  (![pt.1 0 + s * g x, pt.1 1, pt.1 2],
   ![pt.2 0,
     pt.2 1 - s * pt.2 0 * (h4ContractionAngularV1 f 0 x - h4ContractionAngularV1 f 0 (0, x.2)),
     pt.2 2 - s * pt.2 0 * (h4ContractionAngularV1 f 1 x - h4ContractionAngularV1 f 1 (0, x.2))])

end ProjectiveTwistorEinsteinGerms.Cards
