module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_real_geodesic_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_pullback_near_identity_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_near_identity_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_christoffel_cauchy_bound
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The partial Jacobian in the second variable of a jointly analytic map is jointly analytic. -/
theorem S_4_1_family_exponential_joint_v1.jacobian_joint {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] (χ : Q × Point → Point) (W : Set (Q × Point)) (hW : IsOpen W)
    (hχ : AnalyticOnNhd ℂ χ W) (p : Q × Point) (hp : p ∈ W) (a i : Index) :
    AnalyticAt ℂ (fun p' : Q × Point =>
      ActualNonlinearMetricPullback.jacobian (fun z => χ (p'.1, z)) p'.2 a i) p := by
  let E : ((Q × Point) →L[ℂ] Point) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ Point ((0 : Q), (Pi.single i (1 : ℂ) : Point)))
  have hA : AnalyticAt ℂ (fun p' : Q × Point => E (fderiv ℂ χ p')) p :=
    (E.analyticAt _).comp (hχ.fderiv p hp)
  apply hA.congr
  filter_upwards [hW.mem_nhds hp] with p' hp'
  have hd : HasFDerivAt (fun z => χ (p'.1, z))
      ((fderiv ℂ χ p').comp (ContinuousLinearMap.inr ℂ Q Point)) p'.2 :=
    (hχ p' hp').differentiableAt.hasFDerivAt.comp p'.2 (hasFDerivAt_prodMk_right p'.1 p'.2)
  exact (congrArg (fun L : Point →L[ℂ] Point => L (Pi.single i (1 : ℂ)) a) hd.fderiv).symm

theorem S_4_1_family_exponential_joint_v1 (h₁ : T_4_1_uniform_geodesic_flow)
    (h₂ : T_4_1_real_geodesic_hessian) (h₃ : T_4_1_pullback_near_identity_bounds)
    (h₄ : T_4_1_near_identity_cauchy) (h₅ : T_4_1_christoffel_cauchy_bound) :
    T_4_1_family_exponential_joint := by
  have hG := h₁
  unfold T_4_1_uniform_geodesic_flow at hG
  have hE2 := h₂
  unfold T_4_1_real_geodesic_hessian at hE2
  have hE3 := h₃
  unfold T_4_1_pullback_near_identity_bounds at hE3
  have hE4 := h₄
  unfold T_4_1_near_identity_cauchy at hE4
  have hCh := h₅
  unfold T_4_1_christoffel_cauchy_bound at hCh
  unfold T_4_1_family_exponential_joint
  intro ρ₀ K hρ₀
  obtain ⟨r, hr, hrR, hGr⟩ := hG (ρ₀ / 2) (12 * K * K / ρ₀) (half_pos hρ₀)
  have hB1 : 0 < ρ₀ / 2 + r + 1 := by linarith
  refine ⟨min (r / 4) (r ^ 2 / (64 * (ρ₀ / 2 + r + 1))), 64 * K,
    lt_min (by linarith) (div_pos (pow_pos hr 2) (by linarith)),
    (min_le_left _ _).trans (by linarith), ?_⟩
  intro Q _ _ _ U g hU hg hgb
  have hsubR : Metric.ball (0 : Point) (ρ₀ / 2) ⊆ Metric.ball (0 : Point) ρ₀ :=
    Metric.ball_subset_ball (by linarith)
  have hsub1 : Metric.ball (0 : Point) (min (r / 4) (r ^ 2 / (64 * (ρ₀ / 2 + r + 1)))) ⊆
      Metric.ball (0 : Point) r :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))
  have hΓa : ∀ a b m, AnalyticOnNhd ℂ (fun p : Q × Point =>
      connection (fun z => g (p.1, z))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (p.1, z)))
        p.2 a b m) (U ×ˢ Metric.ball (0 : Point) (ρ₀ / 2)) := by
    intro a b m p hp
    have hp0 : p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀ := ⟨hp.1, hsubR hp.2⟩
    exact GenericAnalyticGeodesic.analyticAt_connection_joint (fun q z => g (q, z))
      (fun c d => hg c d p hp0) (hgb p hp0).2.1 a b m
  have hΓb : ∀ p ∈ U ×ˢ Metric.ball (0 : Point) (ρ₀ / 2), ∀ a b m,
      ‖connection (fun z => g (p.1, z))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (p.1, z)))
        p.2 a b m‖ ≤ 12 * K * K / ρ₀ := by
    intro p hp a b m
    refine hCh ρ₀ K (fun z => g (p.1, z)) hρ₀ ?_ ?_ p.2 hp.2 a b m
    · intro x hx c d
      exact (hg c d (p.1, x) ⟨hp.1, hx⟩).comp_of_eq
        ((analyticAt_const (v := p.1)).prod analyticAt_id) rfl
    · intro x hx
      exact (hgb (p.1, x) ⟨hp.1, hx⟩).2.2
  obtain ⟨χ, hχa, hχq⟩ := hGr Q U (fun p a b m => connection (fun z => g (p.1, z))
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (p.1, z)))
      p.2 a b m) hU hΓa hΓb
  have hW : IsOpen (U ×ˢ Metric.ball (0 : Point) r) := hU.prod Metric.isOpen_ball
  refine ⟨χ, fun p hp => hχa p ⟨hp.1, hsub1 hp.2⟩, ?_, ?_⟩
  · intro i j p hp
    have hp' : p ∈ U ×ˢ Metric.ball (0 : Point) r := ⟨hp.1, hsub1 hp.2⟩
    have hmem : (p.1, χ p) ∈ U ×ˢ Metric.ball (0 : Point) ρ₀ :=
      ⟨hp.1, hsubR ((hχq p.1 hp.1).2.2 p.2 hp'.2).1⟩
    have hJ := fun a b =>
      S_4_1_family_exponential_joint_v1.jacobian_joint χ _ hW hχa p hp' a b
    have hgc : ∀ a b, AnalyticAt ℂ (fun p' : Q × Point => g (p'.1, χ (p'.1, p'.2)) a b) p :=
      fun a b => (hg a b (p.1, χ p) hmem).comp_of_eq (analyticAt_fst.prod (hχa p hp')) rfl
    change AnalyticAt ℂ (fun p' : Q × Point => ∑ b : Index,
      (∑ a : Index, ActualNonlinearMetricPullback.jacobian (fun z => χ (p'.1, z)) p'.2 a i *
        g (p'.1, χ (p'.1, p'.2)) a b) *
          ActualNonlinearMetricPullback.jacobian (fun z => χ (p'.1, z)) p'.2 b j) p
    apply Finset.analyticAt_fun_sum
    intro b _
    apply AnalyticAt.fun_mul _ (hJ b j)
    apply Finset.analyticAt_fun_sum
    intro a _
    exact (hJ a i).fun_mul (hgc a b)
  · intro q hq
    obtain ⟨h0, hD, hv⟩ := hχq q hq
    refine ⟨h0, hD, fun x hx => ?_⟩
    have hxr : x ∈ Metric.ball (0 : Point) r := hsub1 hx
    obtain ⟨hχR, X, V, hXev, hODE⟩ := hv x hxr
    have hmem : (q, χ (q, x)) ∈ U ×ˢ Metric.ball (0 : Point) ρ₀ := ⟨hq, hsubR hχR⟩
    have hχx : AnalyticAt ℂ (fun z => χ (q, z)) x :=
      (hχa (q, x) ⟨hq, hxr⟩).comp_of_eq ((analyticAt_const (v := q)).prod analyticAt_id) rfl
    have hφa : AnalyticOnNhd ℂ (fun z => χ (q, z) - z) (Metric.ball (0 : Point) r) :=
      fun y hy => ((hχa (q, y) ⟨hq, hy⟩).comp_of_eq
        ((analyticAt_const (v := q)).prod analyticAt_id) rfl).fun_sub analyticAt_id
    have hφb : ∀ y ∈ Metric.ball (0 : Point) r, ‖χ (q, y) - y‖ ≤ ρ₀ / 2 + r := by
      intro y hy
      have h1 := mem_ball_zero_iff.mp (hv y hy).1
      have h2 := mem_ball_zero_iff.mp hy
      calc ‖χ (q, y) - y‖ ≤ ‖χ (q, y)‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ ρ₀ / 2 + r := by linarith
    have hφ0 : fderiv ℂ (fun z => χ (q, z) - z) 0 = 0 := by
      have h : fderiv ℂ (fun z => χ (q, z) - z) 0 =
          ContinuousLinearMap.id ℂ Point - ContinuousLinearMap.id ℂ Point :=
        (hD.sub (hasFDerivAt_id (0 : Point))).fderiv
      rw [h, sub_self]
    have hφ := hE4 r (ρ₀ / 2 + r) (fun z => χ (q, z) - z) hr hφa hφb hφ0 x hx
    have hL : ‖fderiv ℂ (fun z => χ (q, z)) x - ContinuousLinearMap.id ℂ Point‖ ≤ 1 / 2 := by
      have h : fderiv ℂ (fun z => χ (q, z) - z) x =
          fderiv ℂ (fun z => χ (q, z)) x - ContinuousLinearMap.id ℂ Point :=
        (hχx.differentiableAt.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
      rw [h] at hφ
      exact hφ
    have hgq := hgb (q, χ (q, x)) hmem
    obtain ⟨hdet, hbd⟩ := hE3 K (fderiv ℂ (fun z => χ (q, z)) x) (g (q, χ (q, x))) hL
      hgq.2.1 hgq.2.2
    have hheq := hE2 (fun z => χ (q, z)) (fun y a b m => connection (fun z => g (q, z))
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (q, z))) y a b m)
      x X V hχx hXev hODE
    refine ⟨hχx, hsubR hχR, hdet, hbd, ?_⟩
    exact ActualGeodesicNormality.radial_zero_of_acceleration (fun z => χ (q, z))
      (fun z => g (q, z)) x hχx
      (fun c d => (hg c d (q, χ (q, x)) hmem).comp_of_eq
        ((analyticAt_const (v := q)).prod analyticAt_id) rfl)
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (hsubR hχR)] with y hy c d
        exact (hgb (q, y) ⟨hq, hy⟩).1 c d)
      hdet hheq

end ProjectiveTwistorEinsteinGerms.Cards
