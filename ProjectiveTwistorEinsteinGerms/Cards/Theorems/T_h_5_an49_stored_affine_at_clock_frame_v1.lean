module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- With the actual AN49 optics retained, a §5.7 affine object made using the
specified clock frame has exactly the stored affine switches on its actual overlaps. -/
def T_h_5_an49_stored_affine_at_clock_frame_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (p : GenerationParam k),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    p ∈ B.nearby →
    let Y := B.Y p 1
    let S := B.ray p 1
    S = normalizedTractorCompletion Y (W.ray p 1) S →
    ∀ ρX ρ cu, HasAN49ClockReadout P.physicalChart (W.frame p 1) (W.geodesic p 1)
      Y S W.timeRadius ρX ρ cu →
    ∀ C : CalibratedAffineTuple K5Chart,
      (match S with
      | (_, O, φ, _, c, _, G, _, _, Ysec, Tr) =>
        C.O = (fun i j => O i j ∩ C.U i ∩ (φ i j) ⁻¹' C.U j) ∧
        C.phi = φ ∧ C.c = c ∧
        (∀ i j, ∀ z ∈ C.O i j, (G i j z).mulVec (Ysec i z) =
          Ysec j (φ i j z) + C.a i j z •
          ((an20ChartUnit Y j (φ i j z))⁻¹ • Tr j (φ i j z)))) →
      ∀ i j, ∀ z ∈ C.O i j,
        ∀ t ∈ ball (0 : ℂ) B.D.affineRadius,
          storedAffine Y i j (z,t) = (C.phi i j z, (C.c i j z)⁻¹ * t + C.a i j z)

end ProjectiveTwistorEinsteinGerms.Cards
end
