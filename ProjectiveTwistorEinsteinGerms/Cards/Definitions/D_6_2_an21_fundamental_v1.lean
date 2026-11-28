module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy

/-!
# Closed-form clocked optical fundamental matrix (Section 6.2, block AN21)

`an21FundY`, `an21FundSol`, and `an21Fund`.

Manuscript: `source/paper-v1.0/manuscript.md`, §5.3 L925–942, §6.2 L1243.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The solution `σ (a + b time)`. -/
def an21FundY (σX time : ℂ → ℂ) (a b : ℂ) : ℂ → ℂ := fun s => σX s * (a + b * time s)

/-- The two normalized solutions. -/
def an21FundSol (σX time : ℂ → ℂ) (m : ℂ) : Fin 2 → ℂ → ℂ :=
  ![an21FundY σX time (σX 0)⁻¹ (-(m * deriv σX 0)), an21FundY σX time 0 (m * σX 0)]

/-- The fundamental matrix: values and slopes of the two normalized solutions. -/
def an21Fund (σX time : ℂ → ℂ) (m : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
  Matrix.of ![fun c => an21FundSol σX time m c s, fun c => deriv (an21FundSol σX time m c) s]

end ProjectiveTwistorEinsteinGerms.Cards
