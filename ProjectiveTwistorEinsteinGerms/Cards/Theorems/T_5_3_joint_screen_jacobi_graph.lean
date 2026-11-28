module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Set Filter
open scoped Topology

/-- Internal auxiliary card (moser-field, Checks.JointScreenJacobiGraph.jointScreenJacobiGraph): a jointly holomorphic tidal matrix has a jointly analytic normalized screen Jacobi pair whose position block is invertible with analytic graph Y⁻¹Z near every compact parameter set. -/
def T_5_3_joint_screen_jacobi_graph : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (A : Set E),
    (IsOpen A) →
    ∀ (T : ℝ),
    (0 < T) →
    ∀ (R : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i j, DifferentiableOn ℂ (fun p => R p i j) (A ×ˢ ball (0:ℂ) T)) →
    (∃ Y V Z W : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ p ∈ A, IsNormalizedScreenJacobiPair T (fun t => R (p,t))
      (fun t => Y (p,t)) (fun t => V (p,t)) (fun t => Z (p,t)) (fun t => W (p,t))) ∧
    (∀ p ∈ A ×ˢ ball (0:ℂ) T, ∀ i j, AnalyticAt ℂ (fun u => Y u i j) p ∧
      AnalyticAt ℂ (fun u => V u i j) p ∧ AnalyticAt ℂ (fun u => Z u i j) p ∧
      AnalyticAt ℂ (fun u => W u i j) p) ∧
    ∀ K : Set E, IsCompact K → K ⊆ A → ∃ B : Set E, ∃ δ : ℝ,
      IsOpen B ∧ K ⊆ B ∧ B ⊆ A ∧ 0 < δ ∧ δ ≤ T ∧
      ∀ p ∈ B ×ˢ ball (0:ℂ) δ, (Y p).det ≠ 0 ∧
        ∀ i j, AnalyticAt ℂ (fun u => ((Y u)⁻¹ * Z u) i j) p)

end ProjectiveTwistorEinsteinGerms.Cards
