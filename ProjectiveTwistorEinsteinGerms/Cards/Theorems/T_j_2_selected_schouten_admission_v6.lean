module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_regular_lt_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The actual selected form, expressed in the original metric. Its
coefficient is allowed to vary before admission. No initial-value
extension is used. A scalar Schouten endomorphism on a neighborhood
suffices, the scale and numerical label are then forced. -/
def T_j_2_selected_schouten_admission_v6 : Prop :=
  (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∀ᶠ x in 𝓝 (0 : Point),
      normalSchoutenSharp g x = (Λ / 6) • (1 : Matrix Index Index ℂ) ∧
      ∀ (F : Point → Matrix Index Index ℂ) (v : Point),
        j2RegularLTConnV6 g F x v = j6EinsteinLTConn Λ g F x v) ∧
  (∀ (g : MetricField) (x : Point) (c : ℂ), (g x).det ≠ 0 →
    (∀ i j, g x i j = g x j i) →
    normalSchoutenSharp g x = c • (1 : Matrix Index Index ℂ) →
    ∀ i j, generationTraceFreeSchouten g x i j = 0) ∧
  ∀ (ι : Type) (D : I2ProjectiveInfinityData ι), J2IsRegularAffineDomain D →
    let C := i2ToCalibratedAffine D
    ∃ g : MetricField, CalibratedAffineRecovers C g ∧ g 0 = metric ∧
      (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] g) ∧
      ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
        let L := normalProlongationLambda (normalRescaledMetric g ω) ω
        (∀ᶠ x in 𝓝 (0 : Point), j2SelectedCovV6 g ω x = i3InfinityCov (L x / 6)) ∧
        (I2IsAdmittedProjectiveInfinity (L 0) D ↔
          ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, generationTraceFreeSchouten g x a b = 0) ∧
        (I2IsAdmittedProjectiveInfinity (L 0) D →
          IsMarkedEinsteinGerm (L 0) g ∧
          (∀ᶠ x in 𝓝 (0 : Point), L x = L 0 ∧
            j2SelectedCovV6 g ω x = i3InfinityCov (L 0 / 6)))

end ProjectiveTwistorEinsteinGerms.Cards

end
