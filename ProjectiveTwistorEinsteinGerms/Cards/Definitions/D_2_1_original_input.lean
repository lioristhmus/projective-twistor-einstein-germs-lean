module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology

/-!
# The original free input `𝒜_Λ = ℋ₂(T₀) ⊕ ℋ₋₆(T₀)` (Definition 2.1, manuscript line 163)

A class of `ℋ_m(T₀)` is represented by a standard neighborhood `(δ, ρ)` and a function
on its overlap (`IsCechRep`); two representatives give the same class when they are
cohomologous on a common smaller standard neighborhood (`CechCohomologous`). An element
of `𝒜_Λ` is a pair: the weight-`2` component and the weight-`-6` component. The
numerical `Λ` is a label and does not enter the groups. No quotient type is formed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A representative of a class of `ℋ_m(T₀)`: radii `(δ, ρ)` and an overlap function. -/
abbrev CechClassRep := ℝ × ℝ × (CechPt → ℂ)

/-- `a` is an actual representative: `0 < δ`, `1 < ρ` and holomorphic on the overlap. -/
def IsCechClassRep (a : CechClassRep) : Prop := IsCechRep a.1 a.2.1 a.2.2

/-- Two representatives define the same class of `ℋ_m(T₀)`. -/
def CechClassRepEquiv (m : ℤ) (a b : CechClassRep) : Prop :=
  CechCohomologous m a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2

/-- A representative of an element of `𝒜_Λ`: weight `2` first, weight `-6` second. -/
abbrev OriginalInputRep := CechClassRep × CechClassRep

/-- Both components are actual representatives. -/
def IsOriginalInput (a : OriginalInputRep) : Prop := IsCechClassRep a.1 ∧ IsCechClassRep a.2

/-- Equality in `𝒜_Λ`: both components define the same classes. -/
def OriginalInputEquiv (a b : OriginalInputRep) : Prop :=
  CechClassRepEquiv 2 a.1 b.1 ∧ CechClassRepEquiv (-6) a.2 b.2

end ProjectiveTwistorEinsteinGerms.Cards
