module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_primitives
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (moser-field, Checks.ContactRepairLinePrimitive.contactRepairLinePrimitive_spec): the line primitive of a holomorphic family of 1-cocycles is a holomorphic 0-family on a smaller radius whose Čech coboundary is the family. -/
def T_5_contact_repair_line_primitive_spec : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (a b : ℤ) (R R' : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ),
    IsOpen P → -1 ≤ a → -1 ≤ b → 1 < R' → R' < R →
    IsP1P1Family1 P R c → (∀ t ∈ P, IsP1P1Cocycle1 a b R (fun σ τ => c σ τ t)) →
      let f := contactRepairLinePrimitive a b R R' c
      IsP1P1Family0 P R' f ∧
        ∀ t ∈ P, ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap R' σ τ,
          c σ τ t p = p1p1CechDelta0 a b (fun ρ => f ρ t) σ τ p)

end ProjectiveTwistorEinsteinGerms.Cards
