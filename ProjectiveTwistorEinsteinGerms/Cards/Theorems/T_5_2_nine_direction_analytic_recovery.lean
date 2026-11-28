module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

noncomputable section
open Filter
open scoped Topology

/-- Internal auxiliary card (§5, nine-direction metric): if an analytic ten-by-ten matrix
family equals the flat nine-direction system at `x` and `q` solves `M y q(y) = rhs` near `x`,
then `q` is the germ of `y ↦ (M y)⁻¹ rhs` and each component of `q` is analytic at `x`. -/
def T_5_2_nine_direction_analytic_recovery : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (M : E → Matrix (Fin 10) (Fin 10) ℂ) (q : E → Fin 10 → ℂ),
    (∀ i j, AnalyticAt ℂ (fun y => M y i j) x) →
    M x = (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) →
    ∀ (rhs : Fin 10 → ℂ), (∀ᶠ y in 𝓝 x, (M y).mulVec (q y) = rhs) →
    (q =ᶠ[𝓝 x] fun y => ((M y)⁻¹).mulVec rhs) ∧
    ∀ j, AnalyticAt ℂ (fun y => q y j) x

end
end ProjectiveTwistorEinsteinGerms.Cards
