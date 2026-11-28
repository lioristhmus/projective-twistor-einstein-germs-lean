module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_four_coefficients
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Internal auxiliary card (§5): a family over an open `P` (finite-dimensional `E`) of
holomorphic `𝒪(1,1)` one-cocycles on the four-chart cover of radius `R` has, on the smaller
cover of radius `r` (`1 < r < R`), a holomorphic family of primitives whose north-north values at
the four points `(0,0), (1,0), (0,1), (1,1)` vanish. -/
def T_5_normalized_scalar_graph_primitive : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E), IsOpen P → ∀ (R r : ℝ), 1 < r → r < R →
    ∀ (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ), IsP1P1Family1 P R c →
    (∀ x ∈ P, IsP1P1Cocycle1 1 1 R (fun σ τ => c σ τ x)) →
    ∃ g : P1P1Chart → E → ℂ × ℂ → ℂ, IsP1P1Family0 P r g ∧
      (∀ x ∈ P, ∀ σ τ, ∀ q ∈ p1p1Overlap r σ τ,
        c σ τ x q = p1p1CechDelta0 1 1 (fun i => g i x) σ τ q) ∧
      ∀ x ∈ P, ∀ a b : Bool,
        g (false,false) x ((if a then 1 else 0),(if b then 1 else 0)) = 0

end ProjectiveTwistorEinsteinGerms.Cards
