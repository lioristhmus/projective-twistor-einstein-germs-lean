module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_generation_moser_field_near_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter PrescribedMoserField

open scoped Topology BigOperators

local notation "ChartCovector" => (P9Pt →L[ℂ] ℂ)

/-- The actual prescribed field and its marked spatial first jet. -/
private theorem actualGenerationMoserField_near_compactSky (actualGenerationMoserField_near_compactSky_with_uniqueness : T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (t : ℂ) (z : P9Pt) (hz : CompactModelSky z)
    {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    AnalyticAt ℂ (actualGenerationMoserField P i g F) (p,t,z) ∧
      (∀ᶠ v in 𝓝 (p,t,z), let gap := actualHilbertGap P (g v.1) (F v.1) i
        let form := generationMoserPathForm gap v.2.1
        let y := actualGenerationMoserField P i g F v
        form v.2.2 y = 0 ∧ ∀ w, form v.2.2 w = 0 →
          formDeriv form v.2.2 y w = -gap v.2.2 w) ∧
      actualGenerationMoserField P i g F (p,t,z) = 0 ∧
      HasFDerivAt (fun w => actualGenerationMoserField P i g F (p,t,w)) (0 : P9Pt →L[ℂ] P9Pt) z :=
  (actualGenerationMoserField_near_compactSky_with_uniqueness P hP i g F p t z hz
    hNormal hR hRadial hG hF).1

/-- The card `T_6_3_actual_generation_moser_field_near_compact_sky`. -/
theorem S_6_3_actual_generation_moser_field_near_compact_sky_v1
    (card_h1 : T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness) :
    T_6_3_actual_generation_moser_field_near_compact_sky := by
  unfold T_6_3_actual_generation_moser_field_near_compact_sky
  intro U x_2 x_3 P hP i g F p t z hz Λ ρ R hNormal hR hRadial hG hF
  exact @actualGenerationMoserField_near_compactSky card_h1 U x_2 x_3 P hP i g F p t z hz Λ ρ R hNormal hR hRadial hG hF

end ProjectiveTwistorEinsteinGerms.Cards
