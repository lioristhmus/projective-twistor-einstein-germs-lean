module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_on
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_conj_sky_labels
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

/-- K1 for one amplitude on the set `x ∈ B(0, pointRadius)`, `‖E⁻¹x‖ < R/5`. -/
private theorem to7_launchFiniteSkyLabelsOn (launchConjSkyLabels : T_6_3_launch_conj_sky_labels) (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core)
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {Atr : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {ρ₀ R K T : ℝ} {normalized : RayTuple K5Chart}
    (flow : IsHitFlowData g F γ ρ₀ R K T)
    (trans : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (moser : IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P Λ g F γ Atr R T)) D Y)
    (stored : IsLaunchChartNormalization P D Y
      (generationRayTupleWithFrame P Λ g F γ Atr R T) normalized)
    (geom : IsStoredRayGeometry D Y normalized)
    (push : IsPushedForwardSkies D Y (generationRayTupleWithFrame P Λ g F γ Atr R T) normalized)
    (conj : IsConjugateNormalizedOverlaps D Y
      (generationRayTupleWithFrame P Λ g F γ Atr R T) normalized) :
    match normalized with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ‖storedEval Y true x‖ < R / 5 →
        IsSkyChartCompatible O φ (Q x) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q x a b u) (Q x a' b' u') →
            P1P1Same a b u a' b' u' := by
  have leftInv : ∀ j, ∀ z ∈ D.chart j,
      storedMoser Y j true (storedMoser Y j false z) = z := by
    obtain ⟨flowM, fieldM, hM⟩ := moser
    intro j z hz
    exact (hM j z hz).2.2.1
  have alg := launchConjSkyLabels push stored conj leftInv
  have hA₀ := atlas g F γ ρ₀ R K T R T K5Chart P.physicalChart
    (hitTransition F γ T R P.physicalChart) flow flow.1 le_rfl flow.2.1 le_rfl trans
  have hbasic := (basic g F γ ρ₀ R K T R T K5Chart P.physicalChart
    (hitTransition F γ T R P.physicalChart) flow flow.1 le_rfl flow.2.1 le_rfl trans).2
  obtain ⟨U, O, φ, α, c, Q, _, _, _, _, _⟩ := normalized
  obtain ⟨-, -, -, -, -, -, -, hA, -⟩ := geom
  intro x hx hy
  have hb := hbasic (storedEval Y true x) hy
  exact ⟨(alg hA₀ hA x hx).1 hb.2.2.1, (alg hA₀ hA x hx).2 hb.2.2.2⟩

/-- The card `T_6_3_to7_launch_finite_sky_labels_on`. -/
theorem S_6_3_to7_launch_finite_sky_labels_on_v1
    (h1 : T_6_3_launch_conj_sky_labels)
    (h2 : T_4_2_sky_basic)
    (h3 : T_4_2_hit_atlas_core) :
    T_6_3_to7_launch_finite_sky_labels_on := by
  unfold T_6_3_to7_launch_finite_sky_labels_on
  intro P D Y Λ g F γ Atr ρ₀ R K T normalized flow trans moser stored geom push conj
  exact @to7_launchFiniteSkyLabelsOn h1 h2 h3 P D Y Λ g F γ Atr ρ₀ R K T normalized flow trans moser stored geom push conj

end ProjectiveTwistorEinsteinGerms.Cards
