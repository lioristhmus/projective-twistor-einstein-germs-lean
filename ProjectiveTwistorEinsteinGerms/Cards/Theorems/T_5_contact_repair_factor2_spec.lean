module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_primitives
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (moser-field, Checks.ContactRepairFactor2.contactRepairFactor2_spec): for a family of 1-cocycles vanishing on the first-factor edges, the second-factor contour operation is a holomorphic 0-family whose Čech coboundary recovers the four edges from the north-north and north-south charts. -/
def T_5_contact_repair_factor2_spec : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (a b : ℤ) (R r : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ),
    IsOpen P → -1 ≤ b → 1 < r → r < R → IsP1P1Family1 P R c →
    (∀ t ∈ P, IsP1P1Cocycle1 a b R (fun σ τ => c σ τ t)) →
    (∀ t ∈ P, ∀ p ∈ p1p1Overlap R (false, false) (true, false),
      c (false, false) (true, false) t p = 0) →
    (∀ t ∈ P, ∀ p ∈ p1p1Overlap R (false, true) (true, true),
      c (false, true) (true, true) t p = 0) →
      let f := contactRepairFactor2 b r c
      IsP1P1Family0 P r f ∧
        ∀ t ∈ P,
          (∀ p ∈ p1p1Overlap r (false, false) (true, false),
            c (false, false) (true, false) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, false) (true, false) p) ∧
          (∀ p ∈ p1p1Overlap r (false, false) (false, true),
            c (false, false) (false, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, false) (false, true) p) ∧
          (∀ p ∈ p1p1Overlap r (false, true) (true, true),
            c (false, true) (true, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, true) (true, true) p) ∧
          (∀ p ∈ p1p1Overlap r (true, false) (true, true),
            c (true, false) (true, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (true, false) (true, true) p))

end ProjectiveTwistorEinsteinGerms.Cards
