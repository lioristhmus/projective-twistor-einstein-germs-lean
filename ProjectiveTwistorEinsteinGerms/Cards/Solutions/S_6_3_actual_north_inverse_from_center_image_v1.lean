module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_north_inverse_from_center_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_north_center_readout

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

private theorem northModelPointInChart (D : GenerationDomains) (dom : HasCommonSkyBuffer D)
    (q : K5Dir) (hq : ‖q‖ < D.directionRadius) :
    let z : P9Pt := ![0, 0, q 0, 0, q 1]
    z ∈ D.chart storedNorthChart ∧ ModelSkyIn D z := by
  let z : P9Pt := ![0, 0, q 0, 0, q 1]
  have hn (s : Fin 2) : ‖q s‖ < D.directionRadius := (norm_le_pi_norm _ _).trans_lt hq
  obtain ⟨δ, hδ, tube⟩ := dom.2.2.2.2.1
  refine ⟨tube _ ?_, ⟨⟨rfl, rfl, rfl⟩, hn 0, hn 1⟩⟩
  exact ⟨by simpa [z] using hδ, by simpa [z] using hδ, by simpa [z] using hδ, hn 0, hn 1⟩

/-- A germ of the right inverse at the correct model center is enough for
the actual stored branch. Membership of the physical center anywhere in
the forward chart image selects the correct point by the stored left inverse. -/
private theorem actualNorthInverseFromCenterImage (launchNorthCenterReadout : T_6_3_launch_north_center_readout)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (R T : ℝ) (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S)
    (moser : IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P Λ g F γ A R T)) D Y)
    (q : K5Dir) (hq : ‖q‖ < D.directionRadius)
    (small : ‖storedNorthOldAngle Y 0 q‖ < D.directionRadius)
    (image : storedNorthPhysicalPoint P Y F γ R T 0 q ∈
      storedMoser Y storedNorthChart false '' D.chart storedNorthChart)
    (continuous : ContinuousAt (fun x => storedNorthPhysicalPoint P Y F γ R T x q) 0)
    (right : ∀ z ∈ D.chart storedNorthChart, ModelSkyIn D z →
      ∀ᶠ w in 𝓝 (storedMoser Y storedNorthChart false z),
        storedMoser Y storedNorthChart false (storedMoser Y storedNorthChart true w) = w) :
    IsActualNorthInverse P Y F γ R T q := by
  let z₀ : P9Pt := ![0, 0, q 0, 0, q 1]
  let M := storedMoser Y storedNorthChart false
  let J := storedMoser Y storedNorthChart true
  let w := fun x : MPt => storedNorthPhysicalPoint P Y F γ R T x q
  have hJ : J (w 0) = z₀ :=
    (launchNorthCenterReadout P D Y S Λ g F γ A R T dom stored center q hq small).1
  obtain ⟨flow, field, hm⟩ := moser
  obtain ⟨z, hz, hmz⟩ := image
  have hleft : J (M z) = z := (hm storedNorthChart z hz).2.2.1
  have heq : z = z₀ := hleft.symm.trans ((congrArg J hmz).trans hJ)
  have hw0 : w 0 = M z₀ := hmz.symm.trans (congrArg M heq)
  obtain ⟨hz₀, hsky⟩ := northModelPointInChart D dom q hq
  have hT : Tendsto w (𝓝 0) (𝓝 (M z₀)) := by
    rw [← hw0]
    exact continuous.tendsto
  exact hT.eventually (right z₀ hz₀ hsky)

/-- The card `T_6_3_actual_north_inverse_from_center_image`. -/
theorem S_6_3_actual_north_inverse_from_center_image_v1
    (h1 : T_6_3_launch_north_center_readout) :
    T_6_3_actual_north_inverse_from_center_image := by
  unfold T_6_3_actual_north_inverse_from_center_image
  intro P D Y S Λ g F γ A R T dom stored center moser q hq small image continuous right
  exact @actualNorthInverseFromCenterImage h1 P D Y S Λ g F γ A R T dom stored center moser q hq small image continuous right

end ProjectiveTwistorEinsteinGerms.Cards
