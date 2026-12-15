module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_affine_shift_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- J.6, the generated affine clock on the two native discs of the second
ruling. The parameter includes the normalized space point and the first
physical angular coordinate. The two physical hits represent the selected
normalized sky. On the actual overlap their inverse signed speeds transform
by the stored contact multiplier and the second projective coordinate,
giving a jointly analytic inhomogeneous term for the clock equation. -/
def T_9_12_mixed_clock_geometry_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k} {Tb Tin : ℝ},
    IsGenerationInput a → IsGenerationPresentation P → IsProp61AnalyticWitness P a Tb Tin W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ p₀ ∈ B.nearby, ∀ (a₀ : Bool) (u₀ : ℂ), ‖u₀‖ ≤ 1 →
      let I := fun b => P.physicalChart.symm (a₀,b)
      let Y := fun t : GenerationParam k × MPt × ℂ => B.Y t.1 1
      let S := fun t : GenerationParam k × MPt × ℂ => B.ray t.1 1
      let X := fun t : GenerationParam k × MPt × ℂ => storedEval (Y t) true t.2.1
      let β := fun b (w : (GenerationParam k × MPt × ℂ) × ℂ) =>
        skyBranch (W.frame w.1.1 1) (W.geodesic w.1.1 1)
          W.timeRadius W.chartRadius (X w.1) (a₀,b) (w.1.2.2,w.2)
      let z := fun b (w : (GenerationParam k × MPt × ℂ) × ℂ) => storedMoser (Y w.1) (I b) true (β b w).1
      let μ := fun b w => ((β b w).2.1 * an20ChartUnit (Y w.1) (I b) (z b w))⁻¹
      let a₀₁ := fun (w : (GenerationParam k × MPt × ℂ) × ℂ) => h1StoredAffineShiftV1 (Y w.1) (I false) (I true) (z false w)
      let c₀₁ := fun (w : (GenerationParam k × MPt × ℂ) × ℂ) => (S w.1).2.2.2.2.1 (I false) (I true) (z false w)
      ∃ (V : Set (GenerationParam k × MPt × ℂ)) (R : ℝ),
        let U := {v : ℂ | ‖v‖ < R}
        let A := {v : ℂ | v ≠ 0 ∧ v ∈ U ∧ v⁻¹ ∈ U}
        IsOpen V ∧ (p₀,0,u₀) ∈ V ∧ 1 < R ∧
        (∀ t ∈ V, t.1 ∈ B.nearby ∧ t.2.1 ∈ ball 0 B.D.pointRadius ∧
          ‖X t‖ < W.chartRadius / 5 ∧ ‖t.2.2‖ < 5/4) ∧
        (∀ b, AnalyticOnNhd ℂ (z b) (V ×ˢ U) ∧ AnalyticOnNhd ℂ (μ b) (V ×ˢ U) ∧
          ∀ w ∈ V ×ˢ U,
            z b w ∈ B.D.chart (I b) ∧
            AtlasSame (S w.1).2.1 (S w.1).2.2.1
              ((S w.1).2.2.2.2.2.1 w.1.2.1 (!a₀) (!b) (-w.1.2.2,-w.2)) (I b,z b w) ∧
            (β b w).1 = storedMoser (Y w.1) (I b) false (z b w) ∧
            (β b w).2.1 ≠ 0 ∧ an20ChartUnit (Y w.1) (I b) (z b w) ≠ 0 ∧ μ b w ≠ 0) ∧
        (∀ t ∈ V, ∀ v ∈ A,
          AtlasSame (S t).2.1 (S t).2.2.1 (I false,z false (t,v)) (I true,z true (t,v⁻¹)) ∧
          c₀₁ (t,v) ≠ 0 ∧ v⁻¹ * μ true (t,v⁻¹) = c₀₁ (t,v) * μ false (t,v)) ∧
        AnalyticOnNhd ℂ a₀₁ (V ×ˢ A) ∧ AnalyticOnNhd ℂ c₀₁ (V ×ˢ A) ∧
        AnalyticOnNhd ℂ (fun w : (GenerationParam k × MPt × ℂ) × ℂ => w.2⁻¹ * μ true (w.1,w.2⁻¹) * a₀₁ w) (V ×ˢ A)

end ProjectiveTwistorEinsteinGerms.Cards
end
