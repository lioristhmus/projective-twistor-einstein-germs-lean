module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_frame_algebra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- Internal auxiliary card (§5.3). A constant change of basis of the same tangent graph, in the same
ray coordinate, preserves the scalar optical potential. Both regular graph
representations are used only on a neighborhood of the point. -/
def T_5_3_optical_potential_constant_frame_change : Prop :=
  ∀ (S T : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ) (A B C D : OpticalFrameMatrix),
    (AnalyticAt ℂ S u) →
    (AnalyticAt ℂ T u) →
    (IsUnit (matDeriv 1 S u).det) →
    (IsUnit (matDeriv 1 T u).det) →
    (IsUnit (A+B*Matrix.of (S u)).det) →
    (∀ᶠ v in 𝓝 u, Matrix.of (T v) * (A+B*Matrix.of (S v)) = C+D*Matrix.of (S v)) →
    (matrixSchwarzian T u = (A+B*Matrix.of (S u)) * matrixSchwarzian S u * (A+B*Matrix.of (S u))⁻¹ ∧
    opticalPotential T u = opticalPotential S u)

end ProjectiveTwistorEinsteinGerms.Cards
