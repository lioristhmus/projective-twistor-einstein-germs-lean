module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_2_tractor_transport_exists_v1.trVec_diff {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {σ ρ : E → ℂ} {μ : E → Point} {x : E} (hσ : DifferentiableAt ℂ σ x)
    (hμ : ∀ m, DifferentiableAt ℂ (fun y => μ y m) x) (hρ : DifferentiableAt ℂ ρ x)
    (l : Fin 6) : DifferentiableAt ℂ (fun y => trVec (σ y) (μ y) (ρ y) l) x := by
  by_cases h0 : l = 0
  · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = σ := by
      funext y
      simp [trVec, h0]
    rw [h]
    exact hσ
  · by_cases h5 : l = 5
    · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = ρ := by
        funext y
        simp [trVec, h5]
      rw [h]
      exact hρ
    · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = fun y => μ y (trUnIdx l) := by
        funext y
        simp [trVec, h0, h5]
      rw [h]
      exact hμ _

theorem S_4_2_tractor_transport_exists_v1 (hL : T_4_2_tractor_linear)
    (hODE : T_holo_linear_ode_star) : T_4_2_tractor_transport_exists := by
  unfold T_4_2_tractor_transport_exists
  intro Λ g F γ ρ₀ R K T hD
  obtain ⟨hR0, h3R, -, -, hball, -, -, -, hρ, hγan, -⟩ := hD
  obtain ⟨-, -, -, -, hExp, -⟩ := hL
  have hODE' := hODE
  unfold T_holo_linear_ode_star at hODE'
  have hT0 : 0 < T := by linarith
  let Ω : Set ((Point × Point) × ℂ) := {p | ‖p.1.1‖ < R ∧ ‖p.1.2‖ < K ∧ ‖p.2‖ < T}
  have hΩo : IsOpen Ω :=
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_fst))
        continuous_const).inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hstar : ∀ p ∈ Ω, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ Ω := by
    intro p hp σ hσ
    refine ⟨hp.1, hp.2.1, ?_⟩
    show ‖(σ : ℂ) * p.2‖ < T
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    calc σ * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
      _ < T := by rw [one_mul]; exact hp.2.2
  let Γ : (Point × Point) × ℂ → Point := fun p => γ p.1.1 p.1.2 p.2
  have hΓan : AnalyticOnNhd ℂ Γ Ω := by
    intro p hp
    have he : AnalyticAt ℂ (fun p : (Point × Point) × ℂ => (p.1.1, p.1.2, p.2)) p :=
      (analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    exact AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun p : (Point × Point) × ℂ => (p.1.1, p.1.2, p.2)) (hγan _ hp) he
  have hline : ∀ p : (Point × Point) × ℂ,
      HasDerivAt (fun τ : ℂ => (p.1, τ)) ((0 : Point × Point), (1 : ℂ)) p.2 := fun p =>
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hV : ∀ p ∈ Ω, deriv (γ p.1.1 p.1.2) p.2 = fderiv ℂ Γ p ((0 : Point × Point), (1 : ℂ)) := by
    intro p hp
    have h := ((hΓan p hp).differentiableAt).hasFDerivAt.comp_hasDerivAt_of_eq p.2 (hline p) rfl
    exact h.deriv
  have hVd : ∀ p ∈ Ω, DifferentiableAt ℂ (fun p : (Point × Point) × ℂ =>
      deriv (γ p.1.1 p.1.2) p.2) p := by
    intro p hp
    have hf : DifferentiableAt ℂ (fun p => fderiv ℂ Γ p ((0 : Point × Point), (1 : ℂ))) p :=
      ((hΓan.fderiv p hp).differentiableAt).clm_apply (differentiableAt_const _)
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [hΩo.mem_nhds hp] with y hy
    exact hV y hy
  have hΓb : ∀ p ∈ Ω, ‖Γ p‖ < ρ₀ := fun p hp => hρ _ _ _ hp.1 hp.2.1 hp.2.2
  have hgd : ∀ p ∈ Ω, ∀ a b, DifferentiableAt ℂ (fun y => g (Γ y) a b) p := fun p hp a b =>
    DifferentiableAt.comp (g := fun y => g y a b) p
      (((hball _ (hΓb p hp)).1 a b).differentiableAt) (hΓan p hp).differentiableAt
  have hcd : ∀ p ∈ Ω, ∀ a b m, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (Γ y) a b m) p :=
    fun p hp a b m => DifferentiableAt.comp
      (g := fun y => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
        y a b m) p
      (ActualMetricCovariantSlotCommutator.analyticAt_connection g _ (hball _ (hΓb p hp)).1
        (hball _ (hΓb p hp)).2.2 a b m).differentiableAt (hΓan p hp).differentiableAt
  let A : (Point × Point) × ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun p =>
    Matrix.of fun l m => trConn Λ g (Γ p) (deriv (γ p.1.1 p.1.2) p.2) (Pi.single m 1) l
  have hAd : ∀ l m, DifferentiableOn ℂ (fun p => A p l m) Ω := by
    intro l m p hp
    refine DifferentiableAt.differentiableWithinAt ?_
    have hVc : ∀ c, DifferentiableAt ℂ
        (fun y : (Point × Point) × ℂ => deriv (γ y.1.1 y.1.2) y.2 c) p :=
      fun c => (differentiableAt_pi.mp (hVd p hp)) c
    have hmp : DifferentiableAt ℂ (fun y => metricPair (g (Γ y)) (deriv (γ y.1.1 y.1.2) y.2)
        (trMu (Pi.single m 1))) p := by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      exact DifferentiableAt.fun_sum fun a _ => (hVc a).mul
        (DifferentiableAt.fun_sum fun b _ => (hgd p hp a b).mul_const _)
    exact S_4_2_tractor_transport_exists_v1.trVec_diff
      (σ := fun y => -metricPair (g (Γ y)) (deriv (γ y.1.1 y.1.2) y.2) (trMu (Pi.single m 1)))
      (μ := fun y => christoffelAction g (Γ y) (deriv (γ y.1.1 y.1.2) y.2)
        (trMu (Pi.single m 1)) + ((Λ / 6) * (Pi.single m 1 : Fin 6 → ℂ) 0 +
          (Pi.single m 1 : Fin 6 → ℂ) 5) • deriv (γ y.1.1 y.1.2) y.2)
      (ρ := fun y => -(Λ / 6) *
        metricPair (g (Γ y)) (deriv (γ y.1.1 y.1.2) y.2) (trMu (Pi.single m 1)))
      hmp.fun_neg
      (fun c => by
        simp only [christoffelAction, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
          ((hcd p hp a b c).mul (hVc a)).mul_const _).add ((hVc c).const_mul _))
      (hmp.const_mul _) l
  obtain ⟨Y, hYd, hY0, hYder⟩ := hODE' (Point × Point) Ω A hΩo hstar hAd
  refine ⟨fun x k t => Y ((x, k), t), fun l m => ?_, fun x k hx hk => ⟨?_, ?_⟩⟩
  · have he : Differentiable ℂ (fun q : Point × Point × ℂ => ((q.1, q.2.1), q.2.2)) :=
      (differentiable_fst.prodMk (differentiable_fst.comp differentiable_snd)).prodMk
        (differentiable_snd.comp differentiable_snd)
    exact (hYd l m).comp he.differentiableOn fun q hq => hq
  · have hmem : (((x, k), (0 : ℂ)) : (Point × Point) × ℂ) ∈ Ω :=
      ⟨hx, hk, by rw [norm_zero]; exact hT0⟩
    exact hY0 _ hmem
  · intro t ht u
    have hmem : (((x, k), t) : (Point × Point) × ℂ) ∈ Ω := ⟨hx, hk, ht⟩
    have h := hYder _ hmem u
    refine h.congr_deriv ?_
    rw [← Matrix.mulVec_mulVec]
    congr 1
    funext l
    rw [hExp]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, Γ]

end ProjectiveTwistorEinsteinGerms.Cards
