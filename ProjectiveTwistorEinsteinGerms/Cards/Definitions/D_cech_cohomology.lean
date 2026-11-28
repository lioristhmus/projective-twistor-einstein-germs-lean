module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart

/-!
# Analytic two-chart Cech germs and their direct-limit equivalence

A representative is a function holomorphic (complex differentiable) on the overlap
of a standard neighborhood with parameters `0 < δ`, `1 < ρ`. Two representatives
define the same class in the direct limit when, on one common smaller standard
neighborhood, their difference is the Cech differential of an actual pair of
holomorphic chart functions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `G` is an actual Cech coboundary on the standard neighborhood `(δ, ρ)`. -/
def CechCoboundaryOn (m : ℤ) (δ ρ : ℝ) (G : CechPt → ℂ) : Prop :=
  ∃ aN aS : CechPt → ℂ,
    DifferentiableOn ℂ aN (cechChartDomain δ ρ) ∧
    DifferentiableOn ℂ aS (cechChartDomain δ ρ) ∧
    ∀ p ∈ cechOverlapDomain δ ρ, G p = cechDiff m aN aS p

/-- `F` is a representative on the standard neighborhood `(δ, ρ)`. -/
def IsCechRep (δ ρ : ℝ) (F : CechPt → ℂ) : Prop :=
  0 < δ ∧ 1 < ρ ∧ DifferentiableOn ℂ F (cechOverlapDomain δ ρ)

/-- Equality of classes in the direct limit under common restriction. -/
def CechCohomologous (m : ℤ) (δ₁ ρ₁ : ℝ) (F₁ : CechPt → ℂ)
    (δ₂ ρ₂ : ℝ) (F₂ : CechPt → ℂ) : Prop :=
  ∃ δ ρ : ℝ, 0 < δ ∧ 1 < ρ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧
    CechCoboundaryOn m δ ρ (fun p => F₁ p - F₂ p)

end ProjectiveTwistorEinsteinGerms.Cards
