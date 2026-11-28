module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_1_contact_section_push
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). The scalar Čech coboundary on a genuine triple overlap gives the vector
coboundary in the farthest chart, with the full transport of the first edge. -/
def T_5_1_contact_cech_differential_vectors : Prop :=
  ∀ (j k : K5Chart) (x : P9Pt),
    (x ∈ k5Overlap j k) →
    ∀ (bij bjk bik h : P9Pt → ℂ),
    (DifferentiableAt ℂ bij x) →
    (DifferentiableAt ℂ bjk (k5Transition j k x)) →
    (DifferentiableAt ℂ bik (k5Transition j k x)) →
    ((fun z => bjk z + contactSectionPush j k bij z - bik z)
      =ᶠ[𝓝 (k5Transition j k x)] h) →
    (let y := k5Transition j k x
    p81ContactVector bjk y + fderiv ℂ (k5Transition j k) x (p81ContactVector bij x) -
      p81ContactVector bik y = p81ContactVector h y)

end ProjectiveTwistorEinsteinGerms.Cards
