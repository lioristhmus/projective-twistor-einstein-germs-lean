module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_analytic_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_on
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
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

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem to8Regular_at {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {parent : Set E}
    {Z : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn base Tc parent Z)
    {p : GenerationParam k} (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun v : ℂ × E => Z p v.1 v.2) ((0 : ℂ), x) :=
  AnalyticAt.comp (g := fun w : GenerationParam k × ℂ × E => Z w.1 w.2.1 w.2.2)
    (f := fun v : ℂ × E => (p, v.1, v.2))
    (h (p, 0, x) ⟨hp, Metric.mem_closedBall_self hTc, hx⟩)
    (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))

/-- K1 on the analytic side, uniform in the amplitude: for `(ε, x)` near `(0, 0)` the
normalized sky `Q_ε(x)` of `B.ray p ε` is chart compatible and injective on labels. -/
private theorem to8_launchAnalyticSkyLabels_uniform (to7_launchFiniteSkyLabelsOn : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to7_launch_finite_sky_labels_on) (basic : T_4_2_sky_basic)
    (atlas : T_4_2_hit_atlas_core) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k}
    (hWit : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) :
    ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match B.ray p w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u' := by
  obtain ⟨⟨-, -, hnb⟩, dom, hTc, hTcb, -, hreg, -, -, hamp⟩ := hB
  obtain ⟨hpt, -, -, -, -, -, -, hballCore, _mg, -, hcp⟩ := dom
  have hcoreParent : ∀ s x, x ∈ B.D.core s → x ∈ B.D.parent s :=
    fun s _ hx => (hcp s).2.2.1 hx
  obtain ⟨-, -, -, -, -, hWp⟩ := hWit
  have hpb : p ∈ a.base := hnb hp
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  have hball : Metric.closedBall (0 : ℂ) B.Tc ∈ 𝓝 (0 : ℂ) :=
    Metric.closedBall_mem_nhds 0 (by linarith)
  have hsub : ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by
    intro ε hε
    rw [Metric.mem_closedBall] at hε ⊢
    linarith
  obtain ⟨-, -, -, hflow0, -⟩ := hWp p hpb 0 (hsub 0 (Metric.mem_closedBall_self hTc0))
  have hr : 0 < W.chartRadius / 5 := div_pos hflow0.1 (by norm_num)
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) B.D.pointRadius := Metric.mem_ball_self hpt
  have hEi : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => B.Y p v.1 (.evaluation true s) v.2)
      ((0 : ℂ), (0 : MPt)) := fun s =>
    to8Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt) (parent := B.D.parent (.evaluation true s))
      (Z := fun p' ε => B.Y p' ε (.evaluation true s)) (hreg (.evaluation true s)) hp hTc0
      (hcoreParent _ _ ((hballCore 0 h0ball).1 true s))
  have hEa : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (B.Y p v.1) true v.2)
      ((0 : ℂ), (0 : MPt)) := AnalyticAt.pi hEi
  obtain ⟨-, -, -, -, -, -, center0, -⟩ := hamp p hp 0 (Metric.mem_closedBall_self hTc0)
  rcases hS0 : B.ray p 0 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS0] at center0
  obtain ⟨-, hEi0, -⟩ := center0
  have h0 : ‖storedEval (B.Y p ((0 : ℂ), (0 : MPt)).1) true ((0 : ℂ), (0 : MPt)).2‖ <
      W.chartRadius / 5 := by
    show ‖storedEval (B.Y p 0) true 0‖ < W.chartRadius / 5
    rw [hEi0, norm_zero]
    exact hr
  have hsm : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
      ‖storedEval (B.Y p w.1) true w.2‖ < W.chartRadius / 5 :=
    hEa.continuousAt.tendsto.norm.eventually (eventually_lt_nhds h0)
  have hpball : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
      w.2 ∈ Metric.ball (0 : MPt) B.D.pointRadius :=
    (continuous_snd.tendsto ((0 : ℂ), (0 : MPt))).eventually (Metric.ball_mem_nhds 0 hpt)
  have hε := (continuous_fst.tendsto ((0 : ℂ), (0 : MPt))).eventually hball
  filter_upwards [hε, hsm, hpball] with w hw hs hb
  obtain ⟨-, hM, hN, -, hG, -, -, -, -, -, -, -, -, hP, hO⟩ := hamp p hp w.1 hw
  obtain ⟨-, -, -, hD, -, htr, hray, -⟩ := hWp p hpb w.1 (hsub w.1 hw)
  rw [hray] at hM hN hP hO
  exact to7_launchFiniteSkyLabelsOn basic atlas hD htr hM hN hG hP hO w.2 hb hs

/-- The card `T_6_3_to8_launch_analytic_sky_labels_uniform`. -/
theorem S_6_3_to8_launch_analytic_sky_labels_uniform_v1
    (h1 : T_6_3_to7_launch_finite_sky_labels_on)
    (h2 : T_4_2_sky_basic)
    (h3 : T_4_2_hit_atlas_core) :
    T_6_3_to8_launch_analytic_sky_labels_uniform := by
  unfold T_6_3_to8_launch_analytic_sky_labels_uniform
  intro k P a W B hWit hB p hp
  exact @to8_launchAnalyticSkyLabels_uniform (fun _ _ => h1) h2 h3 k P a W B hWit hB p hp

end ProjectiveTwistorEinsteinGerms.Cards
