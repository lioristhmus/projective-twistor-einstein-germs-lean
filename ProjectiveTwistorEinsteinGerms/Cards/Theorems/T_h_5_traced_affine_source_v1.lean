module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology BigOperators

/-- The prescribed analytic construction and the §5.7 affine realization made
with its own AN49 clock frame. The whole transition is read on each retained
overlap on the same (B), at physical amplitude one. The same clock is kept over the full amplitude disk. -/
def T_h_5_traced_affine_source_v1 : Prop :=
  ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
    ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
      ∃ (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
        B.Tc = Tc ∧
        IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc ∧
        FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧
        HasTracedSourceClock P W B ∧
        ∀ p ∈ B.nearby,
          let S := B.ray p 1
          let Y := B.Y p 1
          let Tclock := fun i z => (an20ChartUnit Y i z)⁻¹ • S.2.2.2.2.2.2.2.2.2.2 i z
          ∃ (V : K5Chart → Set P9Pt) (C : CalibratedAffineTuple K5Chart) (g : MetricField),
            IsContactDualTranslation S V Tclock ∧
            IsCalibratedAffineObject (a.label p) C ∧ CalibratedAffineRecovers C g ∧ RayRecoversT S g ∧
            IsMarkedEinsteinGerm (a.label p) g ∧
            germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
            germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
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
