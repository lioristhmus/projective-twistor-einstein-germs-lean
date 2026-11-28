module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_heavy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_label_at_mark_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_finite
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_analytic_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem tzhRegular_at {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {parent : Set E}
    {Z : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn base Tc parent Z)
    {p : GenerationParam k} (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun v : ℂ × E => Z p v.1 v.2) ((0 : ℂ), x) :=
  AnalyticAt.comp (g := fun w : GenerationParam k × ℂ × E => Z w.1 w.2.1 w.2.2)
    (f := fun v : ℂ × E => (p, v.1, v.2))
    (h (p, 0, x) ⟨hp, Metric.mem_closedBall_self hTc, hx⟩)
    (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))

private theorem tz_heavyStatement (centralStoredAngle_on_direction_ball : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → (T_4_2_sky_branch) → (T_4_2_hit_estimates) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y p 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y p 0) S) → (IsStoredRayGeometry D (Y p 0) S) → (∀ s, StoredRayAnalyticOn base Tc D Y s) → ∀ (i : K5Chart), (∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i q‖ < D.directionRadius) → ∀ q : K5Dir, ‖q‖ < D.directionRadius → centralStoredAngle (Y p 0) i q = -q ∧
      centralStoredPhysicalHit P (Y p 0) F γ R T i q ∈ storedMoser (Y p 0) i false '' D.chart i)) (launchLabelAtMark_of_centralDirection : T_4_2_sky_branch → T_4_2_hit_estimates → T_6_3_launch_label_at_mark_of_central_direction) (launchSeedOfCentralDirection : T_6_3_launch_seed_of_central_direction) (to6_launchOnGraph_analytic : T_6_3_to6_launch_on_graph_analytic) (to6_launchOnGraph_finite : T_6_3_to6_launch_on_graph_finite) (to7_launchFiniteSkyLabels_uniform : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to7_launch_finite_sky_labels_uniform) (to8_launchAnalyticSkyLabels_uniform : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to8_launch_analytic_sky_labels_uniform) (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) : TZHeavyStatement := by
  intro k P a E F W B hF hWit hB N p hp i x hx
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  refine ⟨fun L A Q Y witness => ?_, ?_⟩
  · have witness' := witness
    dsimp only [TR4FiniteWitness] at witness'
    obtain ⟨_, _, _, tF, cF, rF, sF, _, _⟩ := witness'
    obtain ⟨dF, -, -⟩ := hF.2.2 N p hpF
    obtain ⟨-, hN0, -, hG0, -, -, -, -, hCD0, -⟩ := sF.self_of_nhds
    have hT0 := tF.1.self_of_nhds
    have atMarkF : ∀ q : K5Dir, ‖q‖ < (F.domain N p).directionRadius →
        generationLaunchLabel (Y 0) i 0 q = (q 0, q 1) := fun q hq =>
      launchLabelAtMark_of_centralDirection branch est P _ Y _ _ _ _ _ _ _ _ _ _ hT0.1 hT0.2.2 dF
        hN0 cF hG0 rF hCD0 i q hq
    have hOn := to6_launchOnGraph_finite tF dF cF hG0 rF sF i atMarkF hx
    have dom' := dF
    obtain ⟨hpt, -, -, -, -, -, -, hballCore, _mg, -, hcp⟩ := dom'
    have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) (F.domain N p).pointRadius :=
      Metric.mem_ball_self hpt
    have hEa : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) true v.2)
        ((0 : ℂ), (0 : MPt)) :=
      AnalyticAt.pi fun s => tzhRegular_at (base := (Set.univ : Set (GenerationParam 0)))
        (Tc := 0) (E := MPt) (parent := (F.domain N p).parent (.evaluation true s))
        (Z := fun _ ε => Y ε (.evaluation true s)) (rF (.evaluation true s))
        (Set.mem_univ 0) le_rfl ((hcp _).2.2.1 ((hballCore 0 h0ball).1 true s))
    have center0' := cF
    rcases hS0 : Q 0 with ⟨U, O, φ, α, c, Q', G1, G2, G3, G4, G5⟩
    rw [hS0] at center0'
    obtain ⟨-, hEi0, -⟩ := center0'
    have hK1 := to7_launchFiniteSkyLabels_uniform basic atlas dF tF sF hEa.continuousAt hEi0
    exact ⟨atMarkF, hOn, hK1⟩
  · have hB' := hB
    obtain ⟨⟨-, -, hnb⟩, dB, hTc, hTcb, -, hreg, -, -, hamp⟩ := hB'
    have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
    obtain ⟨-, -, hNB0, -, hGB0, -, hCB0, -, -, -, -, hCDB0, -⟩ :=
      hamp p hpB 0 (Metric.mem_closedBall_self hTc0)
    have hWit' := hWit
    obtain ⟨-, -, -, -, -, hWp⟩ := hWit'
    have hsub0 : (0 : ℂ) ∈ closedBall (0 : ℂ) W.Tb := mem_closedBall_self (by linarith)
    obtain ⟨-, -, -, hD0, -, htr0, hray0, -⟩ := hWp p (hnb hpB) 0 hsub0
    rw [hray0] at hNB0
    have atMarkB : ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
        generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1) := by
      intro q hq
      have hball := centralStoredAngle_on_direction_ball B.nearby p hpB B.Tc hTc0 branch est P B.D
        B.Y (B.ray p 0) _ _ _ _ _ _ _ _ _ hD0 htr0 dB hNB0 hCB0 hGB0 hreg i
        (launchSeedOfCentralDirection dB hCDB0 i) q hq
      have e0 : B.Y p 0 (.graphDirectionInverse i 0) (0, q) = -q 0 := congrFun hball.1 0
      have e1 : B.Y p 0 (.graphDirectionInverse i 1) (0, q) = -q 1 := congrFun hball.1 1
      simp only [generationLaunchLabel, e0, e1, neg_neg]
    exact ⟨atMarkB, to6_launchOnGraph_analytic hWit hB hpB i atMarkB hx,
      to8_launchAnalyticSkyLabels_uniform basic atlas hWit hB hpB⟩

/-- The card `T_6_3_launch_heavy`. -/
theorem S_6_3_launch_heavy_v1
    (h1 : T_6_3_central_stored_angle_on_direction_ball)
    (h2 : T_6_3_launch_label_at_mark_of_central_direction)
    (h3 : T_6_3_launch_seed_of_central_direction)
    (h4 : T_6_3_to6_launch_on_graph_analytic)
    (h5 : T_6_3_to6_launch_on_graph_finite)
    (h6 : T_6_3_to7_launch_finite_sky_labels_uniform)
    (h7 : T_6_3_to8_launch_analytic_sky_labels_uniform)
    (h8 : T_4_2_sky_basic)
    (h9 : T_4_2_hit_atlas_core)
    (h10 : T_4_2_sky_branch)
    (h11 : T_4_2_hit_estimates) :
    T_6_3_launch_heavy := by
  unfold T_6_3_launch_heavy
  exact @tz_heavyStatement (by unfold T_6_3_central_stored_angle_on_direction_ball at h1; intro a1 a2 a3 a4 a5 a6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30; exact @h1 a1 a2 a3 a4 a5 a6 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30) (fun _ _ => h2) h3 h4 h5 (fun _ _ => h6) (fun _ _ => h7) h8 h9 h10 h11

end ProjectiveTwistorEinsteinGerms.Cards
