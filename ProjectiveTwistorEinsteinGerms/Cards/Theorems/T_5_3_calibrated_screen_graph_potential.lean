module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- A common constant calibration of the physical Jacobi columns puts
the three Wronskians in the normalized form. The calibrated columns have
the same position graph, which reads the curvature trace of this screen. -/
def T_5_3_calibrated_screen_graph_potential : Prop :=
  ∀ (Y Z : ℂ → Fin 2 → Fin 2 → ℂ) (R : Matrix (Fin 2) (Fin 2) ℂ) (u c a : ℂ),
    (a^2 * c = 1) →
    (AnalyticAt ℂ Y u) →
    (AnalyticAt ℂ Z u) →
    (∀ᶠ t in 𝓝 u, (Matrix.of (Y t)).det ≠ 0) →
    (∀ᶠ t in 𝓝 u,
      let A := Matrix.of (Y t)
      let B := matDeriv 1 Y t
      let C := Matrix.of (Z t)
      let D := matDeriv 1 Z t
      A.transpose * D - B.transpose * C = c • 1 ∧
      A.transpose * B = B.transpose * A ∧ C.transpose * D = D.transpose * C) →
    (matDeriv 2 Y u + R * Matrix.of (Y u) = 0) →
    (let G : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (Matrix.of (Y t))⁻¹ * Matrix.of (Z t)
    (matDeriv 1 G u).det ≠ 0 ∧ opticalPotential G u = (1/2:ℂ) * R.trace)

end ProjectiveTwistorEinsteinGerms.Cards
