module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_of_bound
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private theorem zeroTaylorBound (hCoeffs : T_6_3_taylor_coeff_bound)
    (hSum : T_6_3_taylor_hasSum) (hTail : T_6_3_geometric_tail)
    (N : ℕ) (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R)) (hbd : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ M)
    (hZero : ∀ k ≤ N, ampTaylorCoeff f k = 0) (z : ℂ) (hz : ‖z‖ < R / 2) :
    ‖f z‖ ≤ (2 * M / R ^ (N + 1)) * ‖z‖ ^ (N + 1) := by
  let q := ‖z‖ / R
  have hq : 0 ≤ q := div_nonneg (norm_nonneg _) hR.le
  have hqHalf : q < 1 / 2 := (div_lt_iff₀ hR).mpr (by linarith)
  let a (k : ℕ) : ℂ := z ^ k • ampTaylorCoeff f k
  have hD := hf.mono Metric.ball_subset_closedBall
  have hA : HasSum a (f z) := hSum ℂ f R z hD (hz.trans (half_lt_self hR))
  have hAbd (k : ℕ) : ‖a k‖ ≤ M * q ^ k := by
    change ‖z ^ k • ampTaylorCoeff f k‖ ≤ _
    rw [norm_smul, norm_pow]
    calc
      ‖z‖ ^ k * ‖ampTaylorCoeff f k‖ ≤ ‖z‖ ^ k * (M / R ^ k) :=
        mul_le_mul_of_nonneg_left (hCoeffs ℂ f R M hR hD hf.continuousOn hbd k)
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := by dsimp [q]; rw [div_pow]; ring
  have hPartial : ∑ k ∈ Finset.range (N + 1), a k = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    simp only [a, hZero k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]
  have h := hTail ℂ a (f z) M q hq (by linarith) hA hAbd N
  rw [hPartial, sub_zero] at h
  calc
    ‖f z‖ ≤ M * q ^ (N + 1) / (1 - q) := h
    _ ≤ M * q ^ (N + 1) / (1 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hM (pow_nonneg hq _)) (by norm_num) (by linarith)
    _ = _ := by dsimp [q]; rw [div_pow]; ring

theorem S_6_jet_multivariate_comp_outer_v1
    (hCoeffs : T_6_3_taylor_coeff_bound) (hSum : T_6_3_taylor_hasSum)
    (hTail : T_6_3_geometric_tail) (hJet : T_6_jet_trunc_eq_of_bound) :
    T_6_jet_multivariate_comp_outer := by
  intro E _ _ N F G Y hY hF hG hEq
  let H : ℂ × E → ℂ := fun p => F p - G p
  let M := ‖H (0, Y 0)‖ + 1
  have hH : AnalyticAt ℂ H (0, Y 0) := hF.sub hG
  have hBnd : ∀ᶠ p in 𝓝 ((0 : ℂ), Y 0), ‖H p‖ < M :=
    hH.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    (hF.eventually_analyticAt.and (hG.eventually_analyticAt.and hBnd))
  have hProd (z : ℂ) (x : E) (hz : z ∈ Metric.ball 0 r) (hx : x ∈ Metric.ball (Y 0) r) :
      AnalyticAt ℂ F (z, x) ∧ AnalyticAt ℂ G (z, x) ∧ ‖H (z, x)‖ < M := by
    apply hBall
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hx)
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hRr : R < r := half_lt_self hr
  have hDisk : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball hRr
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) zero_le_one
  have hAlong : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k ≤ N,
      ampTaylorCoeff (fun ε => F (ε, Y z)) k = ampTaylorCoeff (fun ε => G (ε, Y z)) k :=
    hY.continuousAt.tendsto.eventually hEq
  have hBound : ∀ᶠ z in 𝓝 (0 : ℂ),
      ‖F (z, Y z) - G (z, Y z)‖ ≤ (2 * M / R ^ (N + 1)) * ‖z‖ ^ (N + 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hR),
      hY.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (Y 0) hr), hAlong] with z hz hy hEqz
    let x := Y z
    have hSlice (w : ℂ) (hw : w ∈ Metric.ball 0 r) :
        AnalyticAt ℂ (fun v => F (v, x)) w ∧ AnalyticAt ℂ (fun v => G (v, x)) w := by
      have hPair : AnalyticAt ℂ (fun v : ℂ => (v, x)) w := analyticAt_id.prod analyticAt_const
      have h := hProd w x hw hy
      exact ⟨h.1.comp (f := fun v => (v, x)) hPair, h.2.1.comp (f := fun v => (v, x)) hPair⟩
    have hf : DifferentiableOn ℂ (fun w => H (w, x)) (Metric.closedBall 0 R) := by
      intro w hw
      have h := hSlice w (hDisk hw)
      exact (h.1.sub h.2).differentiableAt.differentiableWithinAt
    have hSphere (w : ℂ) (hw : ‖w‖ = R) : ‖H (w, x)‖ ≤ M :=
      (hProd w x (mem_ball_zero_iff.mpr (by simpa only [hw] using hRr)) hy).2.2.le
    have hZero (k : ℕ) (hk : k ≤ N) : ampTaylorCoeff (fun w => H (w, x)) k = 0 := by
      obtain ⟨hf₀, hg₀⟩ := hSlice 0 (Metric.mem_ball_self hr)
      have hEqk := hEqz k hk
      unfold ampTaylorCoeff at hEqk ⊢
      change ((k.factorial : ℂ))⁻¹ •
        iteratedDeriv k (fun w => F (w, x) - G (w, x)) 0 = 0
      rw [iteratedDeriv_fun_sub hf₀.contDiffAt hg₀.contDiffAt, smul_sub, sub_eq_zero]
      exact hEqk
    exact zeroTaylorBound hCoeffs hSum hTail N _ R M hR hM hf hSphere hZero z
      (mem_ball_zero_iff.mp hz)
  have hPair : AnalyticAt ℂ (fun z => (z, Y z)) 0 := analyticAt_id.prod hY
  have hFY : AnalyticAt ℂ (fun z => F (z, Y z)) 0 := hF.comp (f := fun z => (z, Y z)) hPair
  have hGY : AnalyticAt ℂ (fun z => G (z, Y z)) 0 := hG.comp (f := fun z => (z, Y z)) hPair
  obtain ⟨s, hs, hSmall⟩ := Metric.mem_nhds_iff.mp
    (hBound.and (hFY.eventually_analyticAt.and hGY.eventually_analyticAt))
  exact hJet N _ _ s _ hs
    (fun z hz => (hSmall hz).2.1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hSmall hz).2.2.differentiableAt.differentiableWithinAt)
    (fun z hz => (hSmall hz).1)

end ProjectiveTwistorEinsteinGerms.Cards
