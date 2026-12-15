module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric
open scoped BigOperators

/-- The actual five incidence coordinates and the position in the AN49 clock
frame have common joint holomorphic representatives on a neighborhood of the
whole retained central core of each original angular chart. -/
def T_h_5_an49_joint_position_readout_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (Tb Tin : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsProp61AnalyticWitness P a Tb Tin W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ (Ω : Set (GenerationParam k)), IsOpen Ω → a.retained ⊆ Ω → Ω ⊆ B.nearby →
    ∀ R : ℝ, 1 < R → R < B.Tc →
    ∀ i : K5Chart, ∃ U : Set (H5PositionArg k),
      IsOpen U ∧
      ((a.retained ×ˢ closedBall (0 : ℂ) R) ×ˢ
        (({0} : Set MPt) ×ˢ closedBall (0 : ℂ × ℂ) 1)) ⊆ U ∧
      AnalyticOnNhd ℂ (h5AN49PositionPoint P W B i) U ∧
      AnalyticOnNhd ℂ (h5AN49PositionClock P W B i) U ∧
      ∀ u ∈ U,
        let Y := B.Y u.1.1 u.1.2
        let S := B.ray u.1.1 u.1.2
        let x := u.2.1
        let z := h5AN49PositionPoint P W B i u
        let w := (h5AN49PhysicalPositionHit P W B i u).1
        let e := P.physicalChart
        let F := W.frame u.1.1 u.1.2
        let γ := W.geodesic u.1.1 u.1.2
        let A := W.parallelTractor u.1.1 u.1.2
        let φ := hitTransition F γ W.timeRadius W.chartRadius e
        let Q := S.2.2.2.2.2.1 x i.2 i.1 u.2.2
        let X := storedEval Y true x
        u.1.1 ∈ Ω ∧ u.1.2 ∈ ball 0 B.Tc ∧ x ∈ ball 0 B.D.pointRadius ∧
        ‖X‖ < W.chartRadius / 5 ∧ z ∈ B.D.chart i ∧
        AtlasSame S.2.1 S.2.2.1 Q (i,z) ∧
        w = storedMoser Y i false z ∧
        AtlasSame (W.ray u.1.1 u.1.2).2.1 (W.ray u.1.1 u.1.2).2.2.1
          ((W.ray u.1.1 u.1.2).2.2.2.2.2.1 X (e i).1 (e i).2 (-u.2.2.1,-u.2.2.2))
          (i,w) ∧
        ((∑ l, trX l • skyFrame F γ A W.timeRadius W.chartRadius e φ X l
          (e i).1 (e i).2 (-u.2.2.1,-u.2.2.2) i) =
          trX + h5AN49PositionClock P W B i u •
            ((an20ChartUnit Y i z)⁻¹ • tractorT e i w))

end ProjectiveTwistorEinsteinGerms.Cards
end
