module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_on
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

/-- K1 for the finite witness, uniform in the amplitude: for `(ε, x)` near `(0, 0)` the
normalized sky `Q_ε(x)` is chart compatible and injective on labels. The hypotheses are those of
`launchFiniteSkyLabelsGerm` (v028; the ten conjuncts of v008 as they stand), the continuity of
the stored evaluation inverse in `(ε, x)` at `(0, 0)` and its value `0` there. -/
private theorem to7_launchFiniteSkyLabels_uniform (to7_launchFiniteSkyLabelsOn : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to7_launch_finite_sky_labels_on) (basic : T_4_2_sky_basic)
    (atlas : T_4_2_hit_atlas_core)
    {P : GenerationPresentation} {Λ : ℂ} {N : ℕ}
    {D : GenerationDomains} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    {Y : ℂ → StoredRayTuple ℂ} {normalized : ℂ → RayTuple K5Chart}
    (buf : HasCommonSkyBuffer D)
    (transport : IsLaunchFiniteMetricTransport N P Λ D L A)
    (germ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsConjugateNormalizedOverlaps D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      CentralDirectionStorage (Y ε) ∧ CentralHitTimeStorage D (Y ε))
    (hEc : ContinuousAt (fun v : ℂ × MPt => storedEval (Y v.1) true v.2)
      ((0 : ℂ), (0 : MPt)))
    (hEi0 : storedEval (Y 0) true 0 = 0) :
    ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match normalized w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u' := by
  obtain ⟨ε₁, hε₁⟩ := transport.1.exists
  have hr : 0 < A.chartRadius / 5 := div_pos hε₁.1.1 (by norm_num)
  have h0 : ‖storedEval (Y ((0 : ℂ), (0 : MPt)).1) true ((0 : ℂ), (0 : MPt)).2‖ <
      A.chartRadius / 5 := by
    show ‖storedEval (Y 0) true 0‖ < A.chartRadius / 5
    rw [hEi0, norm_zero]
    exact hr
  have hsm : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
      ‖storedEval (Y w.1) true w.2‖ < A.chartRadius / 5 :=
    hEc.tendsto.norm.eventually (eventually_lt_nhds h0)
  have hball : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
      w.2 ∈ Metric.ball (0 : MPt) D.pointRadius :=
    (continuous_snd.tendsto ((0 : ℂ), (0 : MPt))).eventually (Metric.ball_mem_nhds 0 buf.1)
  have hε := (continuous_fst.tendsto ((0 : ℂ), (0 : MPt))).eventually (germ.and transport.1)
  filter_upwards [hε, hsm, hball] with w hw hs hb
  obtain ⟨⟨hM, hN, -, hG, -, -, hP, hO, -, -⟩, hT⟩ := hw
  rcases hS : normalized w.1 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS] at hN hG hP hO
  exact to7_launchFiniteSkyLabelsOn basic atlas hT.1 hT.2.2 hM hN hG hP hO w.2 hb hs

/-- The card `T_6_3_to7_launch_finite_sky_labels_uniform`. -/
theorem S_6_3_to7_launch_finite_sky_labels_uniform_v1
    (h1 : T_6_3_to7_launch_finite_sky_labels_on)
    (h2 : T_4_2_sky_basic)
    (h3 : T_4_2_hit_atlas_core) :
    T_6_3_to7_launch_finite_sky_labels_uniform := by
  unfold T_6_3_to7_launch_finite_sky_labels_uniform
  intro P Λ N D L A Y normalized buf transport germ hEc hEi0
  exact @to7_launchFiniteSkyLabels_uniform (fun _ _ => h1) h2 h3 P Λ N D L A Y normalized buf transport germ hEc hEi0

end ProjectiveTwistorEinsteinGerms.Cards
