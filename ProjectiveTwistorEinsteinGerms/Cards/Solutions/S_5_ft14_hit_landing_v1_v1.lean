module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_hit_landing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft8_eikonal_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_ray_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft10_fund_ray_clauses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_time_zero_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Proof of `T_5_ft14_hit_landing_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Matrix Filter
open scoped Topology

private theorem ft11_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft11_ray_clauses (h_ft8 : T_5_ft8_eikonal_incidence_v1)
    (M : ℕ) (L : RawSourceOpticalLift) (i : K5Chart) (z : P9Pt)
    (x : ℂ → ℂ → MPt) (x0 : ℂ → MPt) (ρ : ℝ)
    (hx : FT11RayBuildHyp M L.auxMetric (fun e => L.graph e i) ![z 2, z 4] x0 ρ →
      ∃ (c : MPt) (R0 r0 sθ R : ℝ), 0 < R ∧ R ≤ R0 ∧ 0 < sθ ∧
        DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => L.graph p.1 i p.2.1 p.2.2)
          (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) ∧
        (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => L.auxMetric q.1 q.2 a b)
          (ball (0 : ℂ) R0 ×ˢ ball c r0)) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2).det ≠ 0) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2)ᵀ = L.auxMetric q.1 q.2) ∧
        (∀ y ∈ ball c r0, ∀ q ∈ ball (![z 2, z 4] : K5Dir) sθ,
          jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
            (L.auxMetric ε y)⁻¹ y q) = jetTrunc M (fun _ => (0 : ℂ))) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
        ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
          x ε t ∈ ball c r0 ∧
          ∀ w : MPt, metricPair (L.auxMetric ε (x ε t)) (deriv (x ε) t) w =
            fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (x ε t) w)
    (hB : FT11RayBuildHyp M L.auxMetric (fun e => L.graph e i) ![z 2, z 4] x0 ρ)
    (hray : ∀ ε, L.rayPoint ε i z = x ε)
    (h0 : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (x0 ε)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) :
    0 < ρ ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ ball (0 : ℂ) ρ, ∀ v : MPt,
      metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
      fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v) ∧
    (∀ t ∈ ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) := by
  obtain ⟨c, R0, r0, sθ, R, hR, hRR0, hsθ, hG, hax, hdet, hsym, heik, hxA, hxs⟩ := hx hB
  have hρ : 0 < ρ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hρ, _⟩ := hB
    exact hρ
  have hxA' : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => L.rayPoint p.1 i z p.2)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) := by
    have e : (fun p : ℂ × ℂ => L.rayPoint p.1 i z p.2) = fun p : ℂ × ℂ => x p.1 p.2 :=
      funext fun p => congrFun (hray p.1) p.2
    rw [e]
    exact hxA
  have hxm : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, L.rayPoint ε i z t ∈ ball c r0 := by
    intro ε hε t ht
    rw [hray ε]
    exact ((hxs ε hε).2 t ht).1
  have hvel : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, ∀ v : MPt,
      metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
      fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v := by
    intro ε hε t ht v
    rw [hray ε]
    exact ((hxs ε hε).2 t ht).2 v
  have h0' : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z 0)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m) := by
    intro m
    have hev : (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z 0)) ![z 2, z 4] m) =ᶠ[𝓝 0]
        (fun ε => k5Jet1 (L.graph ε i (x0 ε)) ![z 2, z 4] m) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with ε hε
      rw [hray ε, (hxs ε hε).1]
    exact (ft11_jetTrunc_congr M hev).trans (h0 m)
  refine ⟨hρ, ?_, h_ft8.2.2 L i z c hR hρ hRR0 hsθ hG hax hdet hsym
    hxA' hxm hvel heik h0'⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hR] with ε hε
  exact hvel ε hε

section
private theorem ft11o_optical_potential_diff (aux : CoordinateFields.MetricField) (x : ℂ → MPt) {ρ : ℝ}
    (hx : DifferentiableOn ℂ x (Metric.ball (0 : ℂ) ρ))
    (hR : ∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ a b : Index,
      DifferentiableAt ℂ (fun y => generationRicci aux y a b) (x t)) :
    DifferentiableOn ℂ (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
      generationRicci aux (x t) a b * deriv x t a * deriv x t b) (Metric.ball (0 : ℂ) ρ) := by
  have hd : DifferentiableOn ℂ (deriv x) (Metric.ball (0 : ℂ) ρ) := hx.deriv Metric.isOpen_ball
  intro t ht
  have hnhds : Metric.ball (0 : ℂ) ρ ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht
  have hxt : DifferentiableAt ℂ x t := hx.differentiableAt hnhds
  have hdt : DifferentiableAt ℂ (deriv x) t := hd.differentiableAt hnhds
  have hD : ∀ a : Index, HasDerivAt (fun s => deriv x s a) (deriv (fun s => deriv x s a) t) t :=
    fun a => (differentiableAt_pi.1 hdt a).hasDerivAt
  have hRt : ∀ a b : Index, HasDerivAt (fun s => generationRicci aux (x s) a b)
      (fderiv ℂ (fun y => generationRicci aux y a b) (x t) (deriv x t)) t :=
    fun a b => (hR t ht a b).hasFDerivAt.comp_hasDerivAt t hxt.hasDerivAt
  have hP : HasDerivAt (fun s => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
      generationRicci aux (x s) a b * deriv x s a * deriv x s b) _ t :=
    (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      ((hRt a b).mul (hD a)).mul (hD b)).const_mul (1 / 2 : ℂ)
  exact hP.differentiableAt.differentiableWithinAt

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private theorem ft11o_raised_joint (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ (fun y : P × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem ft11o_joint_riemann (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : P × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero => exact Finset.analyticAt_fun_sum Finset.univ (fun m _ => (reg _ m).fun_mul (ft11o_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

end

private theorem ft11o_joint_ricci {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationRicci (g y.1) y.2 a b) u := by
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact ft11o_joint_riemann g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j])

open Metric

private theorem ft11_optical_potential_of_ray (h_osg : T_holo_osgood)
    (aux : ℂ → MetricField) (x : ℂ → ℂ → MPt) (c : MPt)
    {R ρ R0 r0 : ℝ} (hRR0 : R ≤ R0)
    (ha : ∀ a b : Index, DifferentiableOn ℂ (fun p : ℂ × MPt => aux p.1 p.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hdet : ∀ p ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux p.1 p.2).det ≠ 0)
    (hxA : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ))
    (hxm : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, x ε t ∈ ball c r0) :
    ∀ ε ∈ ball (0 : ℂ) R, DifferentiableOn ℂ
      (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
        generationRicci (aux ε) (x ε t) a b * deriv (x ε) t a * deriv (x ε) t b)
      (ball (0 : ℂ) ρ) := by
  intro ε hε
  have hD : IsOpen (ball (0 : ℂ) R0 ×ˢ ball c r0) := isOpen_ball.prod isOpen_ball
  have hεR0 : ε ∈ ball (0 : ℂ) R0 := ball_subset_ball hRR0 hε
  refine ft11o_optical_potential_diff (aux ε) (x ε) ?_ ?_
  · intro t ht
    exact (AnalyticAt.comp (g := fun p : ℂ × ℂ => x p.1 p.2)
      (f := fun t' : ℂ => ((ε, t') : ℂ × ℂ)) (x := t) (hxA (ε, t) (Set.mk_mem_prod hε ht))
      (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  · intro t ht a b
    have hq : ((ε, x ε t) : ℂ × MPt) ∈ ball (0 : ℂ) R0 ×ˢ ball c r0 :=
      Set.mk_mem_prod hεR0 (hxm ε hε t ht)
    have reg : ∀ a' b' : Index,
        AnalyticAt ℂ (fun y : ℂ × Point => aux y.1 y.2 a' b') (ε, x ε t) :=
      fun a' b' => h_osg (ℂ × MPt) _ _ hD (ha a' b') _ hq
    have hRic := ft11o_joint_ricci aux (ε, x ε t) reg (hdet _ hq) a b
    exact (AnalyticAt.comp (g := fun y : ℂ × Point => generationRicci (aux y.1) y.2 a b)
      (f := fun y : MPt => ((ε, y) : ℂ × Point)) (x := x ε t) hRic
      (analyticAt_const.prod analyticAt_id)).differentiableAt

private theorem ft11_ray_potential (h_osg : T_holo_osgood)
    (M : ℕ) (L : RawSourceOpticalLift) (i : K5Chart) (z : P9Pt)
    (x : ℂ → ℂ → MPt) (x0 : ℂ → MPt) (ρ : ℝ)
    (hx : FT11RayBuildHyp M L.auxMetric (fun e => L.graph e i) ![z 2, z 4] x0 ρ →
      ∃ (c : MPt) (R0 r0 sθ R : ℝ), 0 < R ∧ R ≤ R0 ∧ 0 < sθ ∧
        DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => L.graph p.1 i p.2.1 p.2.2)
          (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) ∧
        (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => L.auxMetric q.1 q.2 a b)
          (ball (0 : ℂ) R0 ×ˢ ball c r0)) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2).det ≠ 0) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2)ᵀ = L.auxMetric q.1 q.2) ∧
        (∀ y ∈ ball c r0, ∀ q ∈ ball (![z 2, z 4] : K5Dir) sθ,
          jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
            (L.auxMetric ε y)⁻¹ y q) = jetTrunc M (fun _ => (0 : ℂ))) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
        ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
          x ε t ∈ ball c r0 ∧
          ∀ w : MPt, metricPair (L.auxMetric ε (x ε t)) (deriv (x ε) t) w =
            fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (x ε t) w)
    (hB : FT11RayBuildHyp M L.auxMetric (fun e => L.graph e i) ![z 2, z 4] x0 ρ)
    (hray : ∀ ε, L.rayPoint ε i z = x ε) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableOn ℂ
      (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
        generationRicci (L.auxMetric ε) (L.rayPoint ε i z t) a b *
          deriv (L.rayPoint ε i z) t a * deriv (L.rayPoint ε i z) t b)
      (ball (0 : ℂ) ρ) := by
  obtain ⟨c, R0, r0, sθ, R, hR, hRR0, _, _, hax, hdet, _, _, hxA, hxs⟩ := hx hB
  have hxm : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, x ε t ∈ ball c r0 :=
    fun ε hε t ht => ((hxs ε hε).2 t ht).1
  filter_upwards [ball_mem_nhds (0 : ℂ) hR] with ε hε
  rw [hray ε]
  exact ft11_optical_potential_of_ray h_osg L.auxMetric x c hRR0 hax hdet hxA hxm ε hε

end

private theorem ft11_build_half {M : ℕ} {aux : ℂ → CoordinateFields.MetricField}
    {g : ℂ → MPt → K5Dir → ℂ} {θ : K5Dir} {x0 : ℂ → MPt} {ρ : ℝ}
    (h : FT11RayBuildHyp M aux g θ x0 (2 * ρ)) : FT11RayBuildHyp M aux g θ x0 ρ := by
  obtain ⟨c, m0, ℓ, R0, r0, r, sθ, hR0, hr, hρ2, hsθ, hG, ha, hdet, hsym, haux0, hg0, hx0, hc,
    heik⟩ := h
  have hρ : 0 < ρ := by linarith
  have hk : 0 ≤ ρ * ‖m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1)‖ := mul_nonneg hρ.le (norm_nonneg _)
  refine ⟨c, m0, ℓ, R0, r0, r, sθ, hR0, hr, hρ, hsθ, hG, ha, hdet, hsym, haux0, hg0, hx0, ?_,
    heik⟩
  linarith

private theorem ft11_choice_of_build (h_core : T_5_ft14_ray_core_v1)
    (M : ℕ) (aux : ℂ → CoordinateFields.MetricField)
    (g : ℂ → MPt → K5Dir → ℂ) (θ : K5Dir) (x0 : ℂ → MPt) (ρ : ℝ)
    (h : FT11RayBuildHyp M aux g θ x0 (2 * ρ)) :
    ∃ (c : MPt) (R0 r0 sθ R : ℝ), 0 < R ∧ R ≤ R0 ∧ 0 < sθ ∧
      DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
        (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) ∧
      (∀ a b : Index,
        DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) (ball (0 : ℂ) R0 ×ˢ ball c r0)) ∧
      (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2).det ≠ 0) ∧
      (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2)ᵀ = aux q.1 q.2) ∧
      (∀ y ∈ ball c r0, ∀ q ∈ ball θ sθ,
        jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => g ε p.1 p.2) (aux ε y)⁻¹ y q) =
          jetTrunc M (fun _ => (0 : ℂ))) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
        ft11Sel (ft9RayFieldOf (aux p.1) (g p.1) θ) (x0 p.1) (2 * ρ) p.2)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) 0 = x0 ε ∧
        ∀ t ∈ ball (0 : ℂ) ρ,
          ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t ∈ ball c r0 ∧
          ∀ w : MPt,
            metricPair (aux ε (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t))
              (deriv (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ)) t) w =
            fderiv ℂ (fun y => g ε y θ)
              (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t) w := by
  obtain ⟨c, m0, ℓ, R0, r0, r, sθ, hR0, hr, hρ2, hsθ, hG, ha, hdet, hsym, haux0, hg0, hx0, hc,
    heik⟩ := h
  have hρ : 0 < ρ := by linarith
  have hm : DifferentiableOn ℂ (fun q : ℂ × MPt => ((q.1, q.2, θ) : ℂ × MPt × K5Dir))
      (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
    (differentiable_fst.prodMk (differentiable_snd.prodMk
      (differentiable_const θ))).differentiableOn
  have hmaps : Set.MapsTo (fun q : ℂ × MPt => ((q.1, q.2, θ) : ℂ × MPt × K5Dir))
      (ball (0 : ℂ) R0 ×ˢ ball c r0) (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) :=
    fun q hq => Set.mk_mem_prod hq.1 (Set.mk_mem_prod hq.2 (mem_ball_self hsθ))
  have hg : DifferentiableOn ℂ (fun q : ℂ × MPt => g q.1 q.2 θ)
      (ball (0 : ℂ) R0 ×ˢ ball c r0) := hG.comp hm hmaps
  obtain ⟨R, hR, hRR0, hA, hS⟩ := h_core.2.2.2.2.1 aux g θ x0 c m0 ℓ hR0 hr hρ hg ha hdet
    hsym haux0 hg0 hx0 hc
  exact ⟨c, R0, r0, sθ, R, hR, hRR0, hsθ, hG, ha, hdet, hsym, heik, hA, hS⟩

private theorem ft11_ray_clauses_and_potential
    (h_ft8 : T_5_ft8_eikonal_incidence_v1)
    (h_core : T_5_ft14_ray_core_v1)
    (h_osg : T_holo_osgood)
    (M : ℕ) (L : RawSourceOpticalLift) (i : K5Chart)
    (z : P9Pt) (x0 : ℂ → MPt) (ρ : ℝ)
    (hB2 : FT11RayBuildHyp M L.auxMetric (fun e => L.graph e i) ![z 2, z 4] x0 (2 * ρ))
    (hray : ∀ ε, L.rayPoint ε i z =
      ft11Sel (ft9RayFieldOf (L.auxMetric ε) (L.graph ε i) ![z 2, z 4]) (x0 ε) (2 * ρ))
    (h0 : ∀ m : Fin 5, jetTrunc M (fun ε => k5Jet1 (L.graph ε i (x0 ε)) ![z 2, z 4] m) =
      jetTrunc M (fun _ => z m)) :
    0 < ρ ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ ball (0 : ℂ) ρ, ∀ v : MPt,
      metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
      fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v) ∧
    (∀ t ∈ ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableOn ℂ
      (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
        generationRicci (L.auxMetric ε) (L.rayPoint ε i z t) a b *
          deriv (L.rayPoint ε i z) t a * deriv (L.rayPoint ε i z) t b)
      (ball (0 : ℂ) ρ)) := by
  have hx := ft11_choice_of_build h_core M L.auxMetric (fun e => L.graph e i) ![z 2, z 4] x0 ρ hB2
  have hB := ft11_build_half hB2
  obtain ⟨hρ, hvel, hinc⟩ := ft11_ray_clauses h_ft8 M L i z
    (fun ε t => ft11Sel (ft9RayFieldOf (L.auxMetric ε) (L.graph ε i) ![z 2, z 4]) (x0 ε) (2 * ρ) t)
    x0 ρ (fun _ => hx) hB hray h0
  exact ⟨hρ, hvel, hinc, ft11_ray_potential h_osg M L i z
    (fun ε t => ft11Sel (ft9RayFieldOf (L.auxMetric ε) (L.graph ε i) ![z 2, z 4]) (x0 ε) (2 * ρ) t)
    x0 ρ (fun _ => hx) hB hray⟩

private def ft14sLift (z0 : P9Pt) (q : K5Dir) : P9Pt :=
  z0 + (q 0 - z0 2) • (Pi.single 2 1 : P9Pt) + (q 1 - z0 4) • (Pi.single 4 1 : P9Pt)

private theorem ft14s_lift_base (z0 : P9Pt) : ft14sLift z0 ![z0 2, z0 4] = z0 := by
  show z0 + (z0 2 - z0 2) • (Pi.single 2 1 : P9Pt) + (z0 4 - z0 4) • (Pi.single 4 1 : P9Pt) = z0
  simp only [sub_self, zero_smul, add_zero]

private theorem ft14s_lift_dir (z0 : P9Pt) (q : K5Dir) :
    (![ft14sLift z0 q 2, ft14sLift z0 q 4] : K5Dir) = q := by
  funext m
  fin_cases m <;> simp [ft14sLift]

private theorem ft14s_lift_analytic (z0 : P9Pt) (q0 : K5Dir) : AnalyticAt ℂ (ft14sLift z0) q0 := by
  have h0 : AnalyticAt ℂ (fun q : K5Dir => q 0) q0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt q0
  have h1 : AnalyticAt ℂ (fun q : K5Dir => q 1) q0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt q0
  exact (analyticAt_const.add ((h0.sub analyticAt_const).smul analyticAt_const)).add
    ((h1.sub analyticAt_const).smul analyticAt_const)

private theorem ft14_jetLift_zero (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  show (coefficientPolynomial M a).eval 0 = residue M a
  conv_rhs => rw [← coefficientPolynomial_represents M a]
  rw [residue_mk]

private theorem ft14_residue_jetTrunc (M : ℕ) (f : ℂ → ℂ) : residue M (jetTrunc M f) = f 0 := by
  unfold jetTrunc jetTruncPoly
  rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      (Polynomial.C (ampTaylorCoeff f (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hrest, zero_add]
  simp [ampTaylorCoeff]

private theorem ft14_residue_logAction (M : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra M)
    (w : P9Pt) : residue M (generationLogAction M h f w) = 0 := by
  unfold generationLogAction
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]

private theorem ft14_residue_pointFromLog (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart)
    (z : P9Pt) (q : Fin 5) :
    residue M (generationPointFromLog M h i j z q) = k5Transition i j z q := by
  unfold generationPointFromLog
  rw [map_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      residue M (algebraMap ℂ (JetAlgebra M) (((-1 : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) *
        ((generationLogAction M h)^[k + 1]) (fun w => algebraMap ℂ _ (w q))
          (k5Transition i j z)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, Function.iterate_succ_apply', ft14_residue_logAction, mul_zero]
  rw [hrest, zero_add, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, map_one, one_mul]
  simpa using (residue M).commutes (k5Transition i j z q)

private theorem ft14_stage_point_residue (h_coc : T_5_flat_charts_cocycle)
    {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r : ℝ} (hP : IsGenerationPresentation P)
    (hfin : IsFiniteContactStage C)
    (hind : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (hdir : 1 < r) (hann : FT4OverlapInAnnulus C r) :
    (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z := by
  have hov : ∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j := by
    intro i j z hz
    obtain ⟨a2, a4⟩ := hann i j z hz
    have hr0 : (0 : ℝ) < r⁻¹ := inv_pos.2 (by linarith)
    exact ⟨fun hne1 => norm_pos_iff.1 (hr0.trans (a4 hne1)),
      fun hne2 => norm_pos_iff.1 (hr0.trans (a2 hne2))⟩
  refine ⟨hov, fun i j z hz => ?_⟩
  obtain ⟨-, hopen, hdiag, -, -, hinv, -⟩ := hfin
  have hres_eq : ∀ u : P9Pt, ft4PolyTransition C.point 0 i j u =
      fun q => residue (N + 1) (C.point i j u q) :=
    fun u => funext fun q => ft14_jetLift_zero (N + 1) _
  rw [hres_eq z]
  by_cases hij : i = j
  · subst hij
    funext q
    have hzq : z ∈ C.chart i := (hopen i i).2 hz
    rw [(hdiag i).2 z hzq q]
    have htr : k5Transition i i z = z := by
      unfold k5Transition
      simp
    rw [htr]
    simpa using (residue (N + 1)).commutes (z q)
  · by_cases hpi : P.independent i j
    · funext q
      rw [hind i j hpi z hz q]
      exact ft14_residue_pointFromLog (N + 1) (C.logCoeff i j) i j z q
    · have hpji : P.independent j i := (hP.2.2.1 j i (Ne.symm hij)).2 hpi
      let w : P9Pt := fun q => residue (N + 1) (C.point i j z q)
      obtain ⟨hw_ov, hcomp⟩ := hinv i j z hz
      have hji : k5Transition j i w = z := by
        funext q
        have hcq := congrArg (residue (N + 1)) (hcomp q)
        have hL : residue (N + 1) (generationPointComp (N + 1) (C.point j i)
            (C.point i j) z q) = k5Transition j i w q := by
          unfold generationPointComp
          rw [ft14_residue_jetTrunc]
          have hw' : (fun s => jetLift (N + 1) (C.point i j z s) 0) = w :=
            funext fun s => ft14_jetLift_zero (N + 1) _
          rw [hw', ft14_jetLift_zero, hind j i hpji w hw_ov q]
          exact ft14_residue_pointFromLog (N + 1) (C.logCoeff j i) j i w q
        have hR : residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1)) (z q)) = z q := by
          simpa using (residue (N + 1)).commutes (z q)
        exact hL.symm.trans (hcq.trans hR)
      have hcoc := (h_coc.2.1 j i w (hov j i w hw_ov)).2
      rw [hji] at hcoc
      exact hcoc.symm

private theorem ft14_build_to_ft11
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood)
    {M : ℕ} {i : K5Chart} {aux : ℂ → CoordinateFields.MetricField}
    {g : ℂ → MPt → K5Dir → ℂ} {z : P9Pt} {ρ : ℝ}
    (h : FT14RayBuildHyp M i aux g z ρ) :
    FT11RayBuildHyp M aux g ![z 2, z 4] (fun ε => ft14InitPoint (g ε) i z) ρ ∧
      ft14InitPoint (g 0) i z = ft14FlatBase i z ∧
      ∀ m : Fin 5, jetTrunc M (fun ε => k5Jet1 (g ε (ft14InitPoint (g ε) i z)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m) := by
  obtain ⟨c, R0, r0, r, sθ, hR0, hr, hρ, hsθ, hG, ha, hdet, hsym, haux0, hflat, hc, heik⟩ := h
  have hbase_mem : ft14FlatBase i z ∈ ball c r0 := by
    rw [mem_ball, dist_eq_norm]
    have hnn : 0 ≤ ρ * ‖ft2RayDir i z‖ := mul_nonneg hρ.le (norm_nonneg _)
    linarith
  have hG_at : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
      ((0 : ℂ), ft14FlatBase i z, ![z 2, z 4]) :=
    h_osg (ℂ × MPt × K5Dir) _ _ (isOpen_ball.prod (isOpen_ball.prod isOpen_ball)) hG _
      (Set.mk_mem_prod (mem_ball_self hR0) (Set.mk_mem_prod hbase_mem (mem_ball_self hsθ)))
  have hflat_at : ∀ᶠ x in 𝓝 (ft14FlatBase i z), ∀ q : K5Dir, g 0 x q = ft2FlatScalar i x q :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hbase_mem) hflat
  obtain ⟨hinit0, hinitA, -, hinc⟩ := h_tz.1 g i z hG_at hflat_at
  have hinitε : AnalyticAt ℂ (fun ε : ℂ => ft14InitPoint (g ε) i z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => ft14InitPoint (g p.1) i p.2)
      (f := fun ε : ℂ => ((ε, z) : ℂ × P9Pt)) (x := 0) hinitA (analyticAt_id.prod analyticAt_const)
  obtain ⟨R1, hR1, hR1sub⟩ := Metric.mem_nhds_iff.1 hinitε.eventually_analyticAt
  have hR0' : 0 < min R0 R1 := lt_min hR0 hR1
  have hsub : ball (0 : ℂ) (min R0 R1) ⊆ ball (0 : ℂ) R0 := ball_subset_ball (min_le_left R0 R1)
  have hx0 : DifferentiableOn ℂ (fun ε => ft14InitPoint (g ε) i z) (ball (0 : ℂ) (min R0 R1)) :=
    fun ε hε => (hR1sub (ball_subset_ball (min_le_right R0 R1) hε)).differentiableAt.differentiableWithinAt
  refine ⟨⟨c, FixedTangent.metric, fderiv ℂ (fun y' => ft2FlatScalar i y' ![z 2, z 4]) c,
    min R0 R1, r0, r, sθ, hR0', hr, hρ, hsθ, hG.mono (Set.prod_mono hsub Set.Subset.rfl),
    fun a b => (ha a b).mono (Set.prod_mono hsub Set.Subset.rfl),
    fun q hq => hdet q (Set.prod_mono hsub Set.Subset.rfl hq),
    fun q hq => hsym q (Set.prod_mono hsub Set.Subset.rfl hq), haux0,
    fun y hy => h_tz.2.1 i (g 0) c hflat ![z 2, z 4] hy, hx0, ?_, heik⟩,
    hinit0, hinc M⟩
  dsimp only
  rw [hinit0, h_tz.2.2.2.2.2.2.2.1 i z c]
  exact hc

private theorem ft14_start_to_ft11_full
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood)
    {L : RawSourceOpticalLift} {i : K5Chart} {ρ : P9Pt → ℝ}
    {z0 : P9Pt} (h : FT14RayStartHyp L i ρ z0) :
    FT11RayStartHyp L i (fun q => ft14InitPoint (L.graph q.1 i) i q.2) ρ z0 ∧
      ft14InitPoint (L.graph 0 i) i z0 = ft14FlatBase i z0 ∧
      AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => L.graph p.1 i p.2.1 p.2.2)
        ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4]) ∧
      (∀ᶠ u in 𝓝 (ft14FlatBase i z0), ∀ d : K5Dir, L.graph 0 i u d = ft2FlatScalar i u d) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), z0), ∀ m : Fin 5,
        k5Jet1 (L.graph p.1 i (ft14InitPoint (L.graph p.1 i) i p.2)) ![p.2 2, p.2 4] m = p.2 m) := by
  obtain ⟨c, m0, R0, r0, r, ρbar, ρlow, hR0, hr, hlow0, hG, ha, hdet, haux0, hflat, hc, hρ⟩ := h
  have hz0 : z0 ∈ ball z0 R0 := mem_ball_self hR0
  have hρbar : 0 < ρbar := lt_of_lt_of_le hlow0 ((hρ z0 hz0).1.trans (hρ z0 hz0).2)
  have hbase_mem : ft14FlatBase i z0 ∈ ball c r0 := by
    rw [mem_ball, dist_eq_norm]
    have hnn : 0 ≤ ρbar * ‖ft11RayField L i (0, z0) c‖ := mul_nonneg hρbar.le (norm_nonneg _)
    linarith
  have hr0 : 0 < r0 := by
    have hnn : 0 ≤ ‖ft14FlatBase i z0 - c‖ + ρbar * ‖ft11RayField L i (0, z0) c‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg hρbar.le (norm_nonneg _))
    linarith
  have hcc : c ∈ ball c r0 := mem_ball_self hr0
  have hG_at : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => L.graph p.1 i p.2.1 p.2.2)
      ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4]) := by
    have hGa : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
        (((0 : ℂ), ft14sLift z0 ![z0 2, z0 4]), ft14FlatBase i z0) := by
      rw [ft14s_lift_base]
      exact h_osg ((ℂ × P9Pt) × MPt) _ _
        ((isOpen_ball.prod isOpen_ball).prod isOpen_ball) hG _
        (Set.mk_mem_prod (Set.mk_mem_prod (mem_ball_self hR0) hz0) hbase_mem)
    have hm : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
        (((v.1, ft14sLift z0 v.2.2) : ℂ × P9Pt), v.2.1))
        ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4]) := by
      refine AnalyticAt.prod (AnalyticAt.prod analyticAt_fst ?_) ?_
      · exact AnalyticAt.comp (g := ft14sLift z0) (f := fun v : ℂ × MPt × K5Dir => v.2.2)
          (ft14s_lift_analytic z0 _)
          (AnalyticAt.comp (g := fun w : MPt × K5Dir => w.2) (f := fun v : ℂ × MPt × K5Dir => v.2)
            analyticAt_snd analyticAt_snd)
      · exact AnalyticAt.comp (g := fun w : MPt × K5Dir => w.1)
          (f := fun v : ℂ × MPt × K5Dir => v.2) analyticAt_fst analyticAt_snd
    have hcomp := AnalyticAt.comp
      (g := fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
      (f := fun v : ℂ × MPt × K5Dir => (((v.1, ft14sLift z0 v.2.2) : ℂ × P9Pt), v.2.1))
      (x := ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4])) hGa hm
    have e : (fun v : ℂ × MPt × K5Dir => L.graph v.1 i v.2.1 v.2.2) =
        (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4]) ∘
          (fun v : ℂ × MPt × K5Dir => (((v.1, ft14sLift z0 v.2.2) : ℂ × P9Pt), v.2.1)) := by
      funext v
      show L.graph v.1 i v.2.1 v.2.2 =
        L.graph v.1 i v.2.1 ![ft14sLift z0 v.2.2 2, ft14sLift z0 v.2.2 4]
      rw [ft14s_lift_dir]
    rw [e]
    exact hcomp
  have hflat_at : ∀ᶠ x in 𝓝 (ft14FlatBase i z0), ∀ q : K5Dir,
      L.graph 0 i x q = ft2FlatScalar i x q :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hbase_mem) hflat
  obtain ⟨hinit0, hinitA, hinc_ev, -⟩ :=
    h_tz.1 (fun e => L.graph e i) i z0 hG_at hflat_at
  obtain ⟨R1, hR1, hR1sub⟩ := Metric.mem_nhds_iff.1 hinitA.eventually_analyticAt
  have hR0' : 0 < min R0 R1 := lt_min hR0 hR1
  have hsubε : ball (0 : ℂ) (min R0 R1) ⊆ ball (0 : ℂ) R0 := ball_subset_ball (min_le_left R0 R1)
  have hsubz : ball z0 (min R0 R1) ⊆ ball z0 R0 := ball_subset_ball (min_le_left R0 R1)
  have hx0 : DifferentiableOn ℂ (fun q : ℂ × P9Pt => ft14InitPoint (L.graph q.1 i) i q.2)
      (ball (0 : ℂ) (min R0 R1) ×ˢ ball z0 (min R0 R1)) := by
    intro q hq
    have hq1 : q ∈ ball ((0 : ℂ), z0) R1 := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (mem_ball.1 (ball_subset_ball (min_le_right R0 R1) hq.1))
        (mem_ball.1 (ball_subset_ball (min_le_right R0 R1) hq.2))
    exact (hR1sub hq1).differentiableAt.differentiableWithinAt
  refine ⟨⟨c, m0, min R0 R1, r0, r, ρbar, ρlow, hR0', hr, hlow0,
    hG.mono (Set.prod_mono (Set.prod_mono hsubε hsubz) Set.Subset.rfl),
    fun a b => (ha a b).mono (Set.prod_mono hsubε Set.Subset.rfl),
    fun q hq => hdet q (Set.prod_mono hsubε Set.Subset.rfl hq), haux0,
    fun z _ y hy => (h_tz.2.1 i (L.graph 0 i) c hflat ![z 2, z 4] hy).trans
      (h_tz.2.1 i (L.graph 0 i) c hflat ![z 2, z 4] hcc).symm,
    hx0, ?_, fun z hz => hρ z (hsubz hz)⟩, hinit0, hG_at, hflat_at, hinc_ev⟩
  show ‖ft14InitPoint (L.graph 0 i) i z0 - c‖ + ρbar * ‖ft11RayField L i (0, z0) c‖ < r
  rw [hinit0]
  exact hc

private theorem ft14_start_to_ft11
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood)
    {L : RawSourceOpticalLift} {i : K5Chart} {ρ : P9Pt → ℝ} {z0 : P9Pt}
    (h : FT14RayStartHyp L i ρ z0) :
    FT11RayStartHyp L i (fun q => ft14InitPoint (L.graph q.1 i) i q.2) ρ z0 ∧
      ft14InitPoint (L.graph 0 i) i z0 = ft14FlatBase i z0 := by
  obtain ⟨h1, h2, -⟩ := ft14_start_to_ft11_full h_tz h_osg h
  exact ⟨h1, h2⟩

private theorem ft14_ray_start_eq_init (h_core : T_5_ft14_ray_core_v1)
    (L : RawSourceOpticalLift) (i : K5Chart)
    (x0 : ℂ × P9Pt → MPt) (ρ : P9Pt → ℝ) (z0 : P9Pt) (h : FT11RayStartHyp L i x0 ρ z0) :
    ∀ᶠ q in 𝓝 ((0 : ℂ), z0),
      ft11Sel (ft11RayField L i q) (x0 q) (ρ q.2) 0 = x0 q := by
  obtain ⟨c, m0, R0, r0, r, ρbar, ρlow, hR0, hr, hlow0, hG, ha, hdet, haux0, hg0, hx0, hc, hρ⟩ := h
  have hz0 : z0 ∈ ball z0 R0 := mem_ball_self hR0
  have hρbar : 0 < ρbar := lt_of_lt_of_le hlow0 ((hρ z0 hz0).1.trans (hρ z0 hz0).2)
  have hr0 : 0 < r0 := by
    have : 0 ≤ ‖x0 (0, z0) - c‖ + ρbar * ‖ft11RayField L i (0, z0) c‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg hρbar.le (norm_nonneg _))
    linarith
  have hcc : c ∈ ball c r0 := mem_ball_self hr0
  have hF := h_core.2.2.2.2.2 L i z0 c hG ha hdet
  have hflat : ∀ z ∈ ball z0 R0, ∀ y ∈ ball c r0,
      ft11RayField L i (0, z) y = ft11RayField L i (0, z) c := by
    intro z hz y hy
    show (L.auxMetric 0 y)⁻¹ *ᵥ
        (fun j => fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) y (Pi.single j 1)) =
      (L.auxMetric 0 c)⁻¹ *ᵥ
        (fun j => fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) c (Pi.single j 1))
    rw [haux0 y hy, haux0 c hcc, hg0 z hz y hy]
  obtain ⟨R, hR, hRR0, X, -, hX⟩ := h_core.2.2.1 (ft11RayField L i) x0 ρ c z0
    hR0 hr hρbar hF hflat hx0 hc (fun z hz => (hρ z hz).2)
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (Set.mk_mem_prod (mem_ball_self hR) (mem_ball_self hR))] with q hq
  have hq2 : q.2 ∈ ball z0 R0 := ball_subset_ball hRR0 hq.2
  have hpos : 0 < ρ q.2 := lt_of_lt_of_le hlow0 (hρ q.2 hq2).1
  exact ((((hX q hq).2 0 (mem_ball_self hρbar)).2.2 (mem_ball_self hpos))).trans (hX q hq).1

private theorem ft14_ray_at_zero_eq_flat
    (h_core : T_5_ft14_ray_core_v1)
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood)
    {M : ℕ} {i : K5Chart}
    {aux : ℂ → CoordinateFields.MetricField} {g : ℂ → MPt → K5Dir → ℂ} {z : P9Pt} {ρ : ℝ}
    (hB : FT14RayBuildHyp M i aux g z (2 * ρ)) :
    ∀ t ∈ ball (0 : ℂ) ρ,
      ft11Sel (ft9RayFieldOf (aux 0) (g 0) ![z 2, z 4]) (ft14InitPoint (g 0) i z) (2 * ρ) t =
        ft2RayPoint i z t := by
  obtain ⟨-, hinit0, -⟩ := ft14_build_to_ft11 h_tz h_osg hB
  obtain ⟨c, _, r0, r, _, _, hr, hρ2, _, _, _, _, _, haux0, hflat, hc_fit, -⟩ := hB
  have hF0 : DifferentiableOn ℂ (ft9RayFieldOf (aux 0) (g 0) ![z 2, z 4]) (ball c r0) := by
    have heq : Set.EqOn (ft9RayFieldOf (aux 0) (g 0) ![z 2, z 4]) (fun _ => ft2RayDir i z)
        (ball c r0) := by
      intro y hy
      show (aux 0 y)⁻¹ *ᵥ
          (fun b : Index => fderiv ℂ (fun y' => g 0 y' ![z 2, z 4]) y (Pi.single b 1)) =
        ft2RayDir i z
      rw [haux0 y hy, h_tz.2.1 i (g 0) c hflat ![z 2, z 4] hy]
      exact h_tz.2.2.2.2.2.2.2.1 i z c
    exact (differentiableOn_const (ft2RayDir i z)).congr heq
  have hsol : ∀ t ∈ ball (0 : ℂ) (2 * ρ),
      HasDerivAt (ft2RayPoint i z) (ft9RayFieldOf (aux 0) (g 0) ![z 2, z 4] (ft2RayPoint i z t)) t ∧
        ft2RayPoint i z t ∈ ball c r0 := by
    intro t ht
    have hmem : ft2RayPoint i z t ∈ ball c r0 := by
      rw [mem_ball, dist_eq_norm]
      have hsub : ft2RayPoint i z t - c = (ft14FlatBase i z - c) + t • ft2RayDir i z := by
        rw [h_tz.2.2.2.1]
        show (ft2RayBase i z + t • ft2RayDir i z) - c = (ft2RayBase i z - c) + t • ft2RayDir i z
        abel
      rw [hsub]
      have ht_lt : ‖t‖ < 2 * ρ := mem_ball_zero_iff.1 ht
      calc ‖(ft14FlatBase i z - c) + t • ft2RayDir i z‖
          ≤ ‖ft14FlatBase i z - c‖ + ‖t • ft2RayDir i z‖ := norm_add_le _ _
        _ = ‖ft14FlatBase i z - c‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [norm_smul]
        _ ≤ ‖ft14FlatBase i z - c‖ + (2 * ρ) * ‖ft2RayDir i z‖ := by gcongr
        _ < r0 := by linarith
    have hfield : ft9RayFieldOf (aux 0) (g 0) ![z 2, z 4] (ft2RayPoint i z t) = ft2RayDir i z := by
      show (aux 0 (ft2RayPoint i z t))⁻¹ *ᵥ
          (fun b : Index =>
            fderiv ℂ (fun y' => g 0 y' ![z 2, z 4]) (ft2RayPoint i z t) (Pi.single b 1)) =
        ft2RayDir i z
      rw [haux0 _ hmem, h_tz.2.1 i (g 0) c hflat ![z 2, z 4] hmem]
      exact h_tz.2.2.2.2.2.2.2.1 i z c
    rw [hfield]
    refine ⟨?_, hmem⟩
    have hd : HasDerivAt (fun s : ℂ => ft2RayBase i z + s • ft2RayDir i z)
        ((1 : ℂ) • ft2RayDir i z) t :=
      ((hasDerivAt_id' t).smul_const (ft2RayDir i z)).const_add (ft2RayBase i z)
    rwa [one_smul] at hd
  have h0_eq : ft2RayPoint i z 0 = ft14InitPoint (g 0) i z := by
    rw [hinit0, h_tz.2.2.2.1]
    show ft2RayBase i z + (0 : ℂ) • ft2RayDir i z = ft2RayBase i z
    simp
  intro t ht
  exact h_core.2.1 (ft9RayFieldOf (aux 0) (g 0) ![z 2, z 4]) (ft14InitPoint (g 0) i z)
    isOpen_ball hF0 (ft2RayPoint i z) h0_eq hsol t (ball_subset_ball (by linarith) ht)

private theorem ft14_abstractRayFn_def (L : RawSourceOpticalLift) (ρ : K5Chart → P9Pt → ℝ)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    ft14AbstractRayFn L ρ ε i z =
      ft11Sel (ft11RayField L i (ε, z)) (ft14InitPoint (L.graph ε i) i z) (2 * ρ i z) := rfl

private theorem ft14_abstractRayFn_eq_ft9 (L : RawSourceOpticalLift) (ρ : K5Chart → P9Pt → ℝ)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    ft14AbstractRayFn L ρ ε i z =
      ft11Sel (ft9RayFieldOf (L.auxMetric ε) (L.graph ε i) ![z 2, z 4])
        (ft14InitPoint (L.graph ε i) i z) (2 * ρ i z) := rfl

private theorem ft14_abstractHitTime_def {M : ℕ} (L : RawSourceOpticalLift)
    (pt : K5Chart → K5Chart → P9Pt → Fin 5 → JetAlgebra M) (ρ : K5Chart → P9Pt → ℝ)
    (ε : ℂ) (i j : K5Chart) (z : P9Pt) :
    ft14AbstractHitTime L pt ρ ε i j z =
      ft14HitTimeSel j (ft14AbstractRayFn L ρ ε i z)
        (ft14AbstractRayFn L ρ ε j (ft4PolyTransition pt ε i j z) 0) (ft2HitTime i j z) := rfl

set_option maxHeartbeats 400000 in
private theorem ft14_hit_and_landing_abstract
    (h_ft8 : T_5_ft8_eikonal_incidence_v1)
    (h_core : T_5_ft14_ray_core_v1)
    (h_fund : T_5_ft10_fund_ray_clauses_v1)
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood)
    {N : ℕ} (C : GenerationStage (N + 1))
    (L : RawSourceOpticalLift) (r_pt r_dir : ℝ) (ρ : K5Chart → P9Pt → ℝ) (i j : K5Chart)
    (z : P9Pt)
    (hLgraph : L.graph = ft4GraphLift C.graph)
    (hz : z ∈ C.overlap i j)
    (hopen : ∀ a b, IsOpen (C.overlap a b))
    (hhol_pt : ∀ a b q, JetHolomorphicOn (N + 1) (fun w => C.point a b w q) (C.overlap a b))
    (hov_k5 : z ∈ k5Overlap i j)
    (hφ0 : ft4PolyTransition C.point 0 i j z = k5Transition i j z)
    (hlaw : FT4FiveCoordinateLaw C C.graph (Metric.ball (0 : MPt) r_pt) r_dir)
    (hann : FT4OverlapInAnnulus C r_dir)
    (hB14 : FT14RayBuildHyp (N + 1) i L.auxMetric (fun e => L.graph e i) z (2 * ρ i z))
    (hhit_lt : ‖ft2HitTime i j z‖ < ρ i z)
    (hz2 : ‖z 2‖ < r_dir) (hz4 : ‖z 4‖ < r_dir)
    (hstart_j : FT14RayStartHyp L j (fun w => 2 * ρ j w) (ft4PolyTransition C.point 0 i j z))
    (hball_j : ft14FlatBase j (ft4PolyTransition C.point 0 i j z) ∈ Metric.ball (0 : MPt) r_pt) :
    ft14AbstractHitTime L C.point ρ 0 i j z = ft2HitTime i j z ∧
    AnalyticAt ℂ (fun ε => ft14AbstractHitTime L C.point ρ ε i j z) 0 ∧
    ∀ b : Index,
      jetTrunc (N + 1) (fun ε =>
        ft14AbstractRayFn L ρ ε i z (ft14AbstractHitTime L C.point ρ ε i j z) b) =
      jetTrunc (N + 1) (fun ε =>
        ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0 b) := by
  let L0 : RawSourceOpticalLift := { L with rayPoint := ft14AbstractRayFn L ρ }
  obtain ⟨hB11, -, hinc0⟩ := ft14_build_to_ft11 h_tz h_osg hB14
  have hx_choice := ft11_choice_of_build h_core (N + 1) L.auxMetric (fun e => L.graph e i) ![z 2, z 4]
    (fun e => ft14InitPoint (L.graph e i) i z) (ρ i z) hB11
  obtain ⟨-, -, -, -, R_ch, hR_ch, -, -, -, -, -, -, -, hxA_ch, -⟩ := id hx_choice
  have hB_half := ft11_build_half hB11
  obtain ⟨hρ_pos, -, hinc_disc⟩ := ft11_ray_clauses h_ft8 (N + 1) L0 i z
    (fun ε t => ft11Sel (ft9RayFieldOf (L.auxMetric ε) (L.graph ε i) ![z 2, z 4])
      (ft14InitPoint (L.graph ε i) i z) (2 * ρ i z) t)
    (fun e => ft14InitPoint (L.graph e i) i z)
    (ρ i z) (fun _ => hx_choice) hB_half
    (fun ε => ft14_abstractRayFn_eq_ft9 L ρ ε i z) hinc0
  have ht0_ball : ft2HitTime i j z ∈ ball (0 : ℂ) (ρ i z) := mem_ball_zero_iff.2 hhit_lt
  have hx_at : AnalyticAt ℂ (fun q : ℂ × ℂ => ft14AbstractRayFn L ρ q.1 i z q.2)
      ((0 : ℂ), ft2HitTime i j z) := by
    have hxf : (fun q : ℂ × ℂ => ft14AbstractRayFn L ρ q.1 i z q.2) =
        fun q : ℂ × ℂ => ft11Sel (ft9RayFieldOf (L.auxMetric q.1) (L.graph q.1 i) ![z 2, z 4])
          (ft14InitPoint (L.graph q.1 i) i z) (2 * ρ i z) q.2 :=
      funext fun q => congrFun (ft14_abstractRayFn_eq_ft9 L ρ q.1 i z) q.2
    rw [hxf]
    exact hxA_ch ((0 : ℂ), ft2HitTime i j z) (Set.mk_mem_prod (mem_ball_self hR_ch) ht0_ball)
  have hφ_at : AnalyticAt ℂ (fun q : ℂ × P9Pt => ft4PolyTransition C.point q.1 i j q.2)
      ((0 : ℂ), z) :=
    analyticAt_pi_iff.2 fun m =>
      h_fund.2.2.2.1 (hopen i j) (fun w => C.point i j w m) (hhol_pt i j m) hz
  have hφz_at : AnalyticAt ℂ (fun ε : ℂ => ft4PolyTransition C.point ε i j z) 0 :=
    AnalyticAt.comp (g := fun q : ℂ × P9Pt => ft4PolyTransition C.point q.1 i j q.2)
      (f := fun ε : ℂ => ((ε, z) : ℂ × P9Pt)) hφ_at (analyticAt_id.prod analyticAt_const)
  let w0 : P9Pt := ft4PolyTransition C.point 0 i j z
  obtain ⟨hst11, hinit0_j, hGj_at, hflat_j, hinc_j_ev⟩ :=
    ft14_start_to_ft11_full h_tz h_osg hstart_j
  obtain ⟨-, -, hstartA_j, -⟩ := h_core.2.2.2.1 L j
    (fun q => ft14InitPoint (L.graph q.1 j) j q.2) (fun w => 2 * ρ j w) w0 hst11
  have hy_at : AnalyticAt ℂ
      (fun ε : ℂ => ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0) 0 := by
    refine analyticAt_pi_iff.2 fun b => ?_
    have hsf : (fun v : ℂ × P9Pt × ℂ => ft14AbstractRayFn L ρ v.1 j v.2.1 v.2.2 b) =
        fun v : ℂ × P9Pt × ℂ =>
          ft11Sel (ft11RayField L j (v.1, v.2.1)) (ft14InitPoint (L.graph v.1 j) j v.2.1)
            (2 * ρ j v.2.1) v.2.2 b :=
      funext fun v => congrFun (congrFun (ft14_abstractRayFn_def L ρ v.1 j v.2.1) v.2.2) b
    have hst_b : AnalyticAt ℂ
        (fun v : ℂ × P9Pt × ℂ => ft14AbstractRayFn L ρ v.1 j v.2.1 v.2.2 b)
        ((0 : ℂ), w0, (0 : ℂ)) := by
      rw [hsf]
      exact hstartA_j b
    exact AnalyticAt.comp_of_eq
      (g := fun v : ℂ × P9Pt × ℂ => ft14AbstractRayFn L ρ v.1 j v.2.1 v.2.2 b)
      (f := fun ε : ℂ => ((ε, ft4PolyTransition C.point ε i j z, (0 : ℂ)) : ℂ × P9Pt × ℂ))
      hst_b (analyticAt_id.prod (hφz_at.prod analyticAt_const)) rfl
  have hcont_φ : Tendsto (fun ε : ℂ => ((ε, ft4PolyTransition C.point ε i j z) : ℂ × P9Pt))
      (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), w0)) :=
    (analyticAt_id.prod hφz_at).continuousAt.tendsto
  have hev_y :
      (fun ε : ℂ => ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0) =ᶠ[𝓝 0]
      fun ε : ℂ => ft14InitPoint (L.graph ε j) j (ft4PolyTransition C.point ε i j z) := by
    filter_upwards [hcont_φ.eventually (ft14_ray_start_eq_init h_core L j
      (fun q => ft14InitPoint (L.graph q.1 j) j q.2) (fun w => 2 * ρ j w) w0 hst11)] with ε hε
    rw [ft14_abstractRayFn_def]
    exact hε
  have hy0 : ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0 =
      ft14FlatBase j (ft4PolyTransition C.point 0 i j z) :=
    hev_y.eq_of_nhds.trans hinit0_j
  have hx_flat : ∀ t ∈ ball (0 : ℂ) (ρ i z),
      ft14AbstractRayFn L ρ 0 i z t = ft2RayPoint i z t := by
    intro t ht
    rw [ft14_abstractRayFn_eq_ft9]
    exact ft14_ray_at_zero_eq_flat h_core h_tz h_osg hB14 t ht
  have h0_eq : ft14AbstractRayFn L ρ 0 i z (ft2HitTime i j z) =
      ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0 := by
    rw [hx_flat _ ht0_ball, hy0, hφ0]
    exact h_tz.2.2.2.2.2.1 i j z hov_k5
  have htrans : deriv (fun t => ft14AbstractRayFn L ρ 0 i z t (p1Other j.2, p1Other j.1))
      (ft2HitTime i j z) ≠ 0 := by
    have hev_t : (fun t => ft14AbstractRayFn L ρ 0 i z t (p1Other j.2, p1Other j.1)) =ᶠ[𝓝 (ft2HitTime i j z)]
        fun t => ft2RayPoint i z t (p1Other j.2, p1Other j.1) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht0_ball) fun t ht =>
        congrFun (hx_flat t ht) (p1Other j.2, p1Other j.1)
    rw [hev_t.deriv_eq, h_tz.2.2.2.2.2.2.1]
    exact h_tz.2.2.1 i j z hov_k5
  obtain ⟨c_i, R0_i, r0_i, r_i, sθ_i, hR0_i, hr_i, -, hsθ_i, hG_i, -, -, -, -, hflat_i, hc_i, -⟩ :=
    hB14
  have hy0_ci : ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0 ∈ ball c_i r0_i := by
    rw [← h0_eq, hx_flat _ ht0_ball, mem_ball, dist_eq_norm]
    have hsub : ft2RayPoint i z (ft2HitTime i j z) - c_i =
        (ft14FlatBase i z - c_i) + (ft2HitTime i j z) • ft2RayDir i z := by
      rw [h_tz.2.2.2.1]
      show (ft2RayBase i z + (ft2HitTime i j z) • ft2RayDir i z) - c_i =
        (ft2RayBase i z - c_i) + (ft2HitTime i j z) • ft2RayDir i z
      abel
    rw [hsub]
    calc ‖(ft14FlatBase i z - c_i) + (ft2HitTime i j z) • ft2RayDir i z‖
        ≤ ‖ft14FlatBase i z - c_i‖ + ‖(ft2HitTime i j z) • ft2RayDir i z‖ := norm_add_le _ _
      _ = ‖ft14FlatBase i z - c_i‖ + ‖ft2HitTime i j z‖ * ‖ft2RayDir i z‖ := by rw [norm_smul]
      _ ≤ ‖ft14FlatBase i z - c_i‖ + (2 * ρ i z) * ‖ft2RayDir i z‖ := by
          have hlt2 : ‖ft2HitTime i j z‖ ≤ 2 * ρ i z := by linarith [hρ_pos, hhit_lt]
          gcongr
      _ < r0_i := by linarith
  have hGi_at : AnalyticAt ℂ (fun q : ℂ × MPt × K5Dir => L.graph q.1 i q.2.1 q.2.2)
      ((0 : ℂ), ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0, ![z 2, z 4]) :=
    h_osg (ℂ × MPt × K5Dir) _ _ (isOpen_ball.prod (isOpen_ball.prod isOpen_ball)) hG_i _
      (Set.mk_mem_prod (mem_ball_self hR0_i) (Set.mk_mem_prod hy0_ci (mem_ball_self hsθ_i)))
  have hGj_at' : AnalyticAt ℂ (fun q : ℂ × MPt × K5Dir => L.graph q.1 j q.2.1 q.2.2)
      ((0 : ℂ), ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0,
        ![ft4PolyTransition C.point 0 i j z 2, ft4PolyTransition C.point 0 i j z 4]) := by
    rw [hy0]
    exact hGj_at
  have hflat_j' :
      ∀ᶠ u in 𝓝 (ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0),
        ∀ d : K5Dir, L.graph 0 j u d = ft2FlatScalar j u d := by
    rw [hy0]
    exact hflat_j
  have hinc_i0 : k5Jet1 (L.graph 0 i
      (ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0)) ![z 2, z 4] = z := by
    have hfun : L.graph 0 i (ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0) =
        ft2FlatScalar i (ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0) :=
      funext (hflat_i _ hy0_ci)
    rw [hfun, ← h0_eq, hx_flat _ ht0_ball]
    exact h_tz.2.2.2.2.1 i z (ft2HitTime i j z)
  have hinc_i : ∀ᶠ t in 𝓝 (ft2HitTime i j z), ∀ m : Fin 5,
      jetTrunc (N + 1) (fun ε => k5Jet1 (L.graph ε i (ft14AbstractRayFn L ρ ε i z t))
        ![z 2, z 4] m) = jetTrunc (N + 1) (fun _ => z m) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds ht0_ball) hinc_disc
  have hinc_j : ∀ m : Fin 5,
      jetTrunc (N + 1) (fun ε => k5Jet1 (L.graph ε j
        (ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0))
        ![ft4PolyTransition C.point ε i j z 2, ft4PolyTransition C.point ε i j z 4] m) =
      jetTrunc (N + 1) (fun ε => ft4PolyTransition C.point ε i j z m) := by
    intro m
    have hev : (fun ε => k5Jet1 (L.graph ε j
          (ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0))
          ![ft4PolyTransition C.point ε i j z 2, ft4PolyTransition C.point ε i j z 4] m) =ᶠ[𝓝 0]
        fun ε => ft4PolyTransition C.point ε i j z m := by
      filter_upwards [hev_y, hcont_φ.eventually hinc_j_ev] with ε hεy hεinc
      rw [hεy]
      exact hεinc m
    exact ft11_jetTrunc_congr (N + 1) hev
  have hy0_ball :
      ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0 ∈
        Metric.ball (0 : MPt) r_pt := by
    rw [hy0]
    exact hball_j
  have hp : (z 2, z 4) ∈ p1p1Overlap r_dir i.swap j.swap := by
    obtain ⟨a2, a4⟩ := hann i j z hz
    exact ⟨⟨hz2, a2⟩, ⟨hz4, a4⟩⟩
  have hglue :
      ∀ᶠ u in 𝓝 (ft14AbstractRayFn L ρ 0 j (ft4PolyTransition C.point 0 i j z) 0),
        ∀ m : Fin 5,
          jetTrunc (N + 1) (fun ε => ft4PolyTransition C.point ε i j
            (k5Jet1 (L.graph ε i u) ![z 2, z 4]) m) =
          jetTrunc (N + 1) (fun ε => k5Jet1 (L.graph ε j u)
            (k5DirProj (ft4PolyTransition C.point ε i j) (L.graph ε i u) ![z 2, z 4]) m) := by
    filter_upwards [isOpen_ball.mem_nhds hy0_ball] with u hu m
    have hl := hlaw u hu i.swap j.swap (z 2, z 4) hp m
    simp only [Prod.swap_swap, ← hLgraph] at hl
    exact hl
  have hres := h_tz.2.2.2.2.2.2.2.2 (N + 1) j
    (fun ε => L.graph ε i) (fun ε => L.graph ε j)
    (fun ε => ft4PolyTransition C.point ε i j)
    (fun ε t => ft14AbstractRayFn L ρ ε i z t)
    (fun ε => ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0)
    z (ft2HitTime i j z) hx_at hy_at h0_eq htrans hGi_at hGj_at' hφ_at hflat_j'
    hinc_i0 hinc_i hinc_j hglue
  have hht_eq : (fun ε => ft14AbstractHitTime L C.point ρ ε i j z) =
      fun ε => ft14HitTimeSel j (ft14AbstractRayFn L ρ ε i z)
        (ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0)
        (ft2HitTime i j z) :=
    funext fun ε => ft14_abstractHitTime_def L C.point ρ ε i j z
  refine ⟨?_, ?_, ?_⟩
  · rw [ft14_abstractHitTime_def]
    exact hres.1
  · rw [hht_eq]
    exact hres.2.1
  · intro b
    have h1 : (fun ε => ft14AbstractRayFn L ρ ε i z
          (ft14AbstractHitTime L C.point ρ ε i j z) b) =
        fun ε => ft14AbstractRayFn L ρ ε i z
          (ft14HitTimeSel j (ft14AbstractRayFn L ρ ε i z)
            (ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0)
            (ft2HitTime i j z)) b := by
      funext ε
      rw [ft14_abstractHitTime_def]
    rw [h1]
    exact hres.2.2 b

theorem S_5_ft14_hit_landing_v1_v1
    (h_ft8 : T_5_ft8_eikonal_incidence_v1)
    (h_core : T_5_ft14_ray_core_v1)
    (h_fund : T_5_ft10_fund_ray_clauses_v1)
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood)
    (h_coc : T_5_flat_charts_cocycle) :
    T_5_ft14_hit_landing_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ h
    exact ft14_build_to_ft11 h_tz h_osg h
  · intro _ _ _ _ h
    exact ft14_start_to_ft11 h_tz h_osg h
  · intro _ _ C _ hP hfin hind hdir hann
    exact ft14_stage_point_residue h_coc C hP hfin hind hdir hann
  · intro M L i z x0 ρ hB2 hray h0
    exact ft11_ray_clauses_and_potential h_ft8 h_core h_osg M L i z x0 ρ hB2 hray h0
  · intro _ C L r_pt r_dir ρ i j z hLgraph hz hopen hhol_pt hov_k5 hφ0 hlaw hann hB14 hhit_lt
      hz2 hz4 hstart_j hball_j
    exact ft14_hit_and_landing_abstract h_ft8 h_core h_fund h_tz h_osg C L r_pt r_dir ρ i j z
      hLgraph hz hopen hhol_pt hov_k5 hφ0 hlaw hann hB14 hhit_lt hz2 hz4 hstart_j hball_j

end ProjectiveTwistorEinsteinGerms.Cards
