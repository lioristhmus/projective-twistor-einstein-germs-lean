module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_graph_partial_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_graph_scalar_derivatives

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_6_3_finite_graph_scalar_derivatives_v1.main
    (spatial : T_6_amp_coeff_spatial_deriv) (coeff : T_6_jet_coeff_trunc_formula)
    (comp : T_6_jet_multivariate_comp_outer)
    (finiteGraphPartial_analytic : T_6_3_finite_graph_partial_analytic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : ℕ) (F G : ℂ × E → ℂ) (Y : ℂ → E) (aY : AnalyticAt ℂ Y 0)
    (aF : AnalyticAt ℂ F (0,Y 0)) (aG : AnalyticAt ℂ G (0,Y 0))
    (equal : ∀ᶠ p in 𝓝 (Y 0), jetTrunc N (fun ε => F (ε,p)) = jetTrunc N (fun ε => G (ε,p))) :
    jetTrunc N (fun ε => F (ε,Y ε)) = jetTrunc N (fun ε => G (ε,Y ε)) ∧
      ∀ v : E, jetTrunc N (fun ε => fderiv ℂ (fun p => F (ε,p)) (Y ε) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun p => G (ε,p)) (Y ε) v) := by
  unfold T_6_3_finite_graph_partial_analytic at finiteGraphPartial_analytic
  have fixed (p : E) (hp : jetTrunc N (fun ε => F (ε,p)) = jetTrunc N (fun ε => G (ε,p)))
      (k : ℕ) (hk : k ≤ N) :
      ampTaylorCoeff (fun ε => F (ε,p)) k = ampTaylorCoeff (fun ε => G (ε,p)) k := by
    have h := congrArg (fun a => jetCoeff N a k) hp
    change jetCoeff N (jetTrunc N (fun ε => F (ε,p))) k =
      jetCoeff N (jetTrunc N (fun ε => G (ε,p))) k at h
    rw [coeff N (fun ε => F (ε,p)) k, coeff N (fun ε => G (ε,p)) k] at h
    simpa only [ite_eq_left hk] using h
  refine ⟨comp E N F G Y aY aF aG (equal.mono fun p hp k hk => fixed p hp k hk), ?_⟩
  intro v
  let DF : ℂ × E → ℂ := fun w => fderiv ℂ (fun p => F (w.1,p)) w.2 v
  let DG : ℂ × E → ℂ := fun w => fderiv ℂ (fun p => G (w.1,p)) w.2 v
  have aDF : AnalyticAt ℂ DF (0,Y 0) := finiteGraphPartial_analytic aF v
  have aDG : AnalyticAt ℂ DG (0,Y 0) := finiteGraphPartial_analytic aG v
  obtain ⟨R, hR, nearF⟩ := aF.exists_ball_analyticOnNhd
  obtain ⟨S, hS, nearG⟩ := aG.exists_ball_analyticOnNhd
  obtain ⟨r, hr, nearEq⟩ := Metric.mem_nhds_iff.mp equal
  have prodF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (Y 0) R) := by
    apply nearF.mono
    intro w hw
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hw.1) (Metric.mem_ball.mp hw.2)
  have prodG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) S ×ˢ Metric.ball (Y 0) S) := by
    apply nearG.mono
    intro w hw
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hw.1) (Metric.mem_ball.mp hw.2)
  have hMove : ∀ᶠ p in 𝓝 (Y 0), ∀ k ≤ N,
      ampTaylorCoeff (fun ε => DF (ε,p)) k = ampTaylorCoeff (fun ε => DG (ε,p)) k := by
    filter_upwards [Metric.ball_mem_nhds _ hR, Metric.ball_mem_nhds _ hS,
      Metric.ball_mem_nhds _ hr] with p hpF hpG hpEq
    intro k hk
    have g : (fun u => ampTaylorCoeff (fun ε => F (ε,u)) k) =ᶠ[𝓝 p]
        (fun u => ampTaylorCoeff (fun ε => G (ε,u)) k) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hpEq] with u hu
      exact fixed u (nearEq hu) k hk
    have df := (spatial E (Metric.ball (Y 0) R) R F Metric.isOpen_ball hR prodF).2
      k 1 p hpF (fun _ => v)
    have dg := (spatial E (Metric.ball (Y 0) S) S G Metric.isOpen_ball hS prodG).2
      k 1 p hpG (fun _ => v)
    simp only [iteratedFDeriv_one_apply] at df dg
    have derEq := congrArg (fun L : E →L[ℂ] ℂ => L v) g.fderiv_eq
    exact df.symm.trans (derEq.trans dg)
  exact comp E N DF DG Y aY aDF aDG hMove

theorem S_6_3_finite_graph_scalar_derivatives_v1 (h₁ : T_6_amp_coeff_spatial_deriv)
    (h₂ : T_6_jet_coeff_trunc_formula) (h₃ : T_6_jet_multivariate_comp_outer)
    (h₄ : T_6_3_finite_graph_partial_analytic) : T_6_3_finite_graph_scalar_derivatives := by
  unfold T_6_3_finite_graph_scalar_derivatives
  exact S_6_3_finite_graph_scalar_derivatives_v1.main h₁ h₂ h₃ h₄

end ProjectiveTwistorEinsteinGerms.Cards
