module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_fixed_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_analytic_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_analytic_operator_descent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

theorem S_9_7_stored_analytic_operator_descent_v1_v1
    (hInput : T_9_7_stored_f4_fixed_reference_family_v1)
    (hDescent : T_f_6_analytic_descent_v1) (hCocycle : T_9_7_stored_phase_cocycle_v1) :
    T_9_7_stored_analytic_operator_descent_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT isFwd hOrient hDiag
    E A A₀ Φ Ψ H tube C₂ C₃ C₄
  obtain ⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
    hΩ, hRet, hΩB, hO, h3, h4, hActual, hF4⟩ :=
    hInput P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT isFwd hOrient hDiag
  let U := fun i => tube (B.D.chart i)
  let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
  let E₀ := fun i j (f : F1PhasePt → ℂ) q => f (A₀ i j q)
  have h := hDescent.1 K5Chart E Rs M isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
    O3_par O3 O4 h5K5RefOp E₀ H Φ Ψ hF4
  have hParIncl (i j : K5Chart) : O i j ⊆ O_par i j := by
    obtain ⟨_, _, _, _, _, _, hDomains, _⟩ := hF4
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub⟩ := hDomains i j
    exact hSub
  have hImage (i j : K5Chart) (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) Rs)
      (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ O_par i j) :
      A i j μ.2 (s * μ.1) q ∈ U j := by
    have ht' : s * μ.1 ∈ Metric.ball (0 : ℂ) (Rs * Re) := by
      apply mem_ball_zero_iff.mpr
      rw [norm_mul]
      exact mul_lt_mul' (mem_ball_zero_iff.mp hs).le (mem_ball_zero_iff.mp hμ.1)
        (norm_nonneg _) (zero_lt_one.trans hRs)
    have ht := closedBall_subset_closedBall hRT.le (ball_subset_closedBall ht')
    have hSectorQ : q ∈ f1ConicSector := by
      obtain ⟨_, _, _, _, _, hU, hDom, _⟩ := hF4
      obtain ⟨_, _, hBig, _, _, _, _, _, _, _, hMid, _, _, hTgt, _, _, hPar, _⟩ := hDom i j
      exact hU i (hBig (hMid (hTgt (hPar hq))))
    have hSrc := (hActual i j s hs μ hμ q hq).1
    have hA := ((hCocycle P a W B ha hB.1 μ.2 (hΩB hμ.2) (s * μ.1) ht).2.1 i j q ⟨hSectorQ, hSrc⟩).1
    have hGeom := (hB.1.2.2.2.2.2.2.2.2 μ.2 (hΩB hμ.2) (s * μ.1) ht).2.2.2.2.1
    have hCharts := hGeom.1
    have hAtlas := hGeom.2.2.2.2.2.2.2.1
    have hChart := (hAtlas.2.1 j i).2 hA.2
    rw [hCharts] at hChart
    exact ⟨hA.1, hChart⟩
  refine ⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
    hΩ, hRet, hΩB, hO, h3, h4, hF4, h.2.2.1, ?_, ?_⟩
  · intro i j s hs μ hμ q hq
    have hx := hActual i j s hs μ hμ q hq
    exact ⟨hx.1, hImage i j s hs μ hμ q hq, hx.2⟩
  intro i j s hs μ hμ F hF hUnit
  have hu := h.2.2.2.1 i j s hs μ hμ F hF hUnit
  refine ⟨hu.1, ?_⟩
  intro q hq
  exact (hu.2 q hq).trans ((hActual i j s hs μ hμ q (hParIncl i j hq)).2 (f1UnitLog F))

end ProjectiveTwistorEinsteinGerms.Cards

end
