module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology BigOperators

/-- The AN49 clock and metric of the supplied normalization have a calibrated
Darboux realization on every fibre of the open base and the entire closed
amplitude disk. Keep the literal unit bidisc in each native chart and every
stored affine transition. The affine chart subsets may depend on the fibre. -/
def T_h_5_an49_open_calibrated_fibres_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (p : GenerationParam k) (ε : ℂ),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    p ∈ B.nearby → ε ∈ closedBall (0 : ℂ) B.Tc →
    let Y := B.Y p ε
    let S := B.ray p ε
    let S₀ := W.ray p ε
    let Tclock := fun i z => (an20ChartUnit Y i z)⁻¹ • S.2.2.2.2.2.2.2.2.2.2 i z
    S = normalizedTractorCompletion Y S₀ S →
    B.comparison p ε = an49Comparison B.D Y S₀.2.2.2.2.2.2.1 →
    ∀ ρX ρ cu, HasAN49ClockReadout P.physicalChart (W.frame p ε) (W.geodesic p ε)
      Y S W.timeRadius ρX ρ cu →
    ∃ (V : K5Chart → Set P9Pt) (C : CalibratedAffineTuple K5Chart) (g : MetricField),
      IsContactDualTranslation S V Tclock ∧
      IsCalibratedAffineObject (ε * a.label p) C ∧ CalibratedAffineRecovers C g ∧
      RayRecoversT S g ∧ IsMarkedEinsteinGerm (ε * a.label p) g ∧
      h4IsDarbouxCalibratedAffine C ∧
      (∀ i, C.U i ⊆ B.D.chart i) ∧
      (∀ i j, C.O i j ⊆ S.2.1 i j) ∧
      (∀ i j, ∀ z ∈ C.O i j, C.phi i j z = storedPoint Y i j z ∧
        C.c i j z = Y (.multiplier i j false) z) ∧
      (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
        AtlasInChart C.O (C.Q 0 i.2 i.1 q) i ∧
        atlasCoord C.phi (C.Q 0 i.2 i.1 q) i = ![0, 0, q.1, 0, q.2]) ∧
      (match S with
      | (_, O, φ, α, c, Q, G, H, I, Ysec, Tr) =>
        (∀ i, C.U i ⊆ V i) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : K5Chart),
          AtlasInChart O (Q 0 ab1 ab2 z0) i → atlasCoord φ (Q 0 ab1 ab2 z0) i ∈ C.U i) ∧
        C.O = (fun i j => O i j ∩ C.U i ∩ (φ i j) ⁻¹' C.U j) ∧
        C.phi = φ ∧ C.alpha = α ∧ C.c = c ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
        (∀ ab1 ab2 z, C.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O φ (C.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
        (∀ i j, ∀ z ∈ C.O i j,
          (G i j z).mulVec (Tclock i z) = (c i j z)⁻¹ • Tclock j (φ i j z) ∧
          (G i j z).mulVec (Ysec i z) = Ysec j (φ i j z) + C.a i j z • Tclock j (φ i j z)) ∧
        (∀ (i i' : K5Chart) (Φ : P81SourceComparison),
          IsCalibratedChartTransition S V Tclock i i' Φ →
          ∀ z ∈ Φ.ray.source, z ∈ C.O i i' → C.a i i' z = Φ.shift z) ∧
        ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → K5Chart → (Fin 6 → ℂ))
          (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
          (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Ysec Tr E A ιI ξ Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : K5Chart),
            AtlasInChart C.O (C.Q x ab1 ab2 z) i →
            let y := atlasCoord φ (C.Q x ab1 ab2 z) i
            (∑ l, ξ x l • E x l ab1 ab2 z i) = Ysec i y + C.tau x ab1 ab2 z i • Tclock i y) ∧
      ∀ i j, ∀ z ∈ C.O i j, ∀ t ∈ ball (0 : ℂ) B.D.affineRadius,
        storedAffine Y i j (z,t) = (C.phi i j z, (C.c i j z)⁻¹ * t + C.a i j z)

end ProjectiveTwistorEinsteinGerms.Cards
end
