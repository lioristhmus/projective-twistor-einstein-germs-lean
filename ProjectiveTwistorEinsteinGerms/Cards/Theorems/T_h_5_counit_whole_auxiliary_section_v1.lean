module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_trial_selected_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- At physical amplitude one the named comparison of the regenerated and independent
objects identifies both whole auxiliary tractor sections. The source uses the stored
AN49 scale and chart; the target uses the signed root in its given marked root frame.
The section map from target to source is inverse target scale, coordinate pullback
by the actual comparison, then source scale in the metric recovered from the same ray. -/
def T_h_5_counit_whole_auxiliary_section_v1 : Prop :=
  ∀ {k n : ℕ} {ι : Type} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsGenerationPresentation P → IsGenerationInput a → IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ p ∈ B.nearby, IsGeneratedRayAtOne a W B p →
    ∀ (D : CalibratedAffineTuple ι) (gC gD : MetricField)
      (h : CalibratedAffineHom (Fin n) ι) (hInv : CalibratedAffineHom ι (Fin n)),
      RayRecoversT (B.ray p 1) gC → IsMarkedEinsteinGerm (a.label p) gD →
      IsFixedMarkIsometryVia h.base gC gD →
      let χB := storedEval (B.Y p 1) true
      let σB : MPt → ℂ := fun x => B.Y p 1 (.density false) x
      let gB := generationAuxMetric (B.Y p 1) (W.metric p 1)
      let Λ := a.label p
      HasH5ComparisonToGivenLocalRootFrame D gD hInv σB →
      ∀ (β' : MPt → ℂ) (e' : ℂ), AnalyticAt ℂ β' 0 → β' 0 * e' ^ 2 = 1 →
        let ρ := fun y => D.e0 * σB (hInv.base y)
        ∃ r : MPt → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = e' / D.e0 ∧
          let σ' := fun y => r y * ρ y
          let gDaux := normalRescaledMetric gD σ'
          let ID := normalProlongationI gDaux σ'
          let IB := normalProlongationI gB σB
          AnalyticAt ℂ σ' 0 ∧ σ' 0 = e' ∧
          (∀ᶠ y in 𝓝 (0 : MPt), β' y * σ' y ^ 2 = 1) ∧
          pullback χB (W.metric p 1) =ᶠ[𝓝 (0 : MPt)] gC ∧
          gB =ᶠ[𝓝 (0 : MPt)] normalRescaledMetric gC σB ∧
          pullback h.base gDaux =ᶠ[𝓝 (0 : MPt)]
            normalRescaledMetric gB (fun x => σ' (h.base x) / σB x) ∧
          (∀ᶠ x in 𝓝 (0 : MPt),
            HasSameAuxiliaryWholeSectionAt (id : MPt → MPt) gD σ' Λ (h.base x) ∧
            HasSameAuxiliaryWholeSectionAt χB (W.metric p 1) σB Λ x ∧
            normalProlongationLambda gDaux σ' (h.base x) = Λ ∧
            normalProlongationLambda gB σB x = Λ ∧
            normalTractorScaleChange gDaux (fun y => (σ' y)⁻¹) (h.base x) (ID (h.base x)) =
              trI Λ ∧
            normalTractorScaleChange gC σB x
              (normalTractorCoordinatePullback h.base x
                (normalTractorScaleChange gDaux (fun y => (σ' y)⁻¹) (h.base x) (ID (h.base x)))) =
              IB x)

end ProjectiveTwistorEinsteinGerms.Cards

end
