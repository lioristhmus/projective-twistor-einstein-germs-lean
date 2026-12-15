module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- J.6, the native chart of the generated sky. For the supplied analytic
witness and normalization, on an open neighborhood of every central unit
bidisc over the full open parameter and amplitude domain, the normalized
point and inverse signed speed are jointly holomorphic. The point represents
the selected sky, and its Moser image is the original physical branch. -/
def T_9_12_generated_clock_native_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k} {Tb Tin : ℝ},
    IsGenerationInput a → IsGenerationPresentation P → IsProp61AnalyticWitness P a Tb Tin W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ i : K5Chart,
      let z := h5AN49PositionPoint P W B i
      let β := h5AN49PhysicalPositionHit P W B i
      let μ := fun u : H5PositionArg k =>
        ((β u).2.1 * an20ChartUnit (B.Y u.1.1 u.1.2) i (z u))⁻¹
      ∃ U : Set (H5PositionArg k), IsOpen U ∧
        ((B.nearby ×ˢ ball (0 : ℂ) B.Tc) ×ˢ
          (({0} : Set MPt) ×ˢ closedBall (0 : ℂ × ℂ) 1)) ⊆ U ∧
        AnalyticOnNhd ℂ z U ∧ AnalyticOnNhd ℂ μ U ∧
        ∀ u ∈ U,
          let S := B.ray u.1.1 u.1.2
          let Y := B.Y u.1.1 u.1.2
          u.1.1 ∈ B.nearby ∧ u.1.2 ∈ ball 0 B.Tc ∧ u.2.1 ∈ ball 0 B.D.pointRadius ∧
          ‖storedEval Y true u.2.1‖ < W.chartRadius / 5 ∧ ‖u.2.2‖ < 5/4 ∧
          z u ∈ B.D.chart i ∧
          AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 u.2.1 i.2 i.1 u.2.2) (i,z u) ∧
          (β u).1 = storedMoser Y i false (z u) ∧
          (β u).2.1 ≠ 0 ∧ an20ChartUnit Y i (z u) ≠ 0 ∧ μ u ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
end
