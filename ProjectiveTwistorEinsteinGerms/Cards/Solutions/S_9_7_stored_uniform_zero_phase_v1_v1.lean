module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_uniform_zero_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_common_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_zero_point_reference_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_zero_reference_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

private theorem storedUniformZero_flatOverlap_open (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have hCoord (C : Prop) (d : Fin 5) : IsOpen {x : P9Pt | C → x d ≠ 0} := by
    by_cases hC : C
    · rw [show {x : P9Pt | C → x d ≠ 0} = (fun x : P9Pt => x d) ⁻¹' {v : ℂ | v ≠ 0} by
        ext x; simp [hC]]
      exact isOpen_ne.preimage (continuous_apply d)
    · simp [hC]
  exact (hCoord (i.1 ≠ j.1) 4).inter (hCoord (i.2 ≠ j.2) 2)

private theorem storedUniformZero_flatMultiplier_analytic (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ k5Overlap i j) : AnalyticAt ℂ (k5Multiplier i j) z := by
  unfold k5Multiplier
  refine AnalyticAt.fun_mul ?_ ?_
  · by_cases h₁ : i.1 = j.1
    · simp only [h₁, ↓reduceIte]; exact analyticAt_const
    · simp only [h₁, ↓reduceIte]
      exact ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z).fun_inv (hz.1 h₁)
  · by_cases h₂ : i.2 = j.2
    · simp only [h₂, ↓reduceIte]; exact analyticAt_const
    · simp only [h₂, ↓reduceIte]
      exact ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z).fun_inv (hz.2 h₂)

theorem S_9_7_stored_uniform_zero_phase_v1_v1
    (hCommon : T_9_7_stored_common_overlap_v1)
    (hPoint : T_9_7_stored_zero_point_reference_v1)
    (hPhase : T_9_7_stored_zero_reference_v1)
    (hFlat : T_5_1_flat_transition_analytic_at) : T_9_7_stored_uniform_zero_phase_v1 := by
  intro k P a W B ℓ ℓMax K Cc hP hW hB p₀ hp₀ R hR hRB i j z hz
  have hDirection : 1 < B.D.directionRadius := hB.1.2.1.2.1
  have hModel : ModelSkyOverlap B.D i j z :=
    ⟨⟨hz.1.1, hz.1.2.1.trans_lt hDirection, hz.1.2.2.trans_lt hDirection⟩, hz.2.1,
      ⟨hz.2.2.1, hz.2.2.2.1.trans_lt hDirection, hz.2.2.2.2.trans_lt hDirection⟩⟩
  obtain ⟨Ω, r, r', hΩo, hpΩ, hΩsub, hr, _, han, _, hm, hActual⟩ :=
    hCommon P a W B ℓ ℓMax K Cc hB p₀ hp₀ R hR hRB i j z hModel
  obtain ⟨r₀, hr₀, hSubFlat⟩ := Metric.isOpen_iff.mp (storedUniformZero_flatOverlap_open i j) z hz.2.1
  let ρ := min r r₀
  have hρ : 0 < ρ := lt_min hr hr₀
  have hSub : ball z ρ ⊆ ball z r := ball_subset_ball (min_le_left _ _)
  have hFlatSub : ball z ρ ⊆ k5Overlap i j := (ball_subset_ball (min_le_right _ _)).trans hSubFlat
  have h0 : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self (zero_lt_one.trans hR).le
  refine ⟨Ω, ρ, hΩo, hpΩ, hΩsub, hρ, hFlatSub, ?_, ?_⟩
  · intro p hp ε hε y hy
    exact ((hActual p hp ε hε).2.2.2.1 y (hSub hy)).1
  intro p hp
  have hGerm := hPoint P a W B hP hW hB.1 p (hΩsub hp) i j z hz
  have hAn : AnalyticOnNhd ℂ (storedPoint (B.Y p 0) i j) (ball z ρ) := by
    intro y hy
    exact (han ((p, 0), y) ⟨⟨hp, h0⟩, hSub hy⟩).comp (f := fun x : P9Pt => ((p, 0), x))
      (analyticAt_const.prod analyticAt_id)
  let mul₀ (y : P9Pt) := B.Y p 0 (.multiplier i j false) y
  have hStoredMult : AnalyticOnNhd ℂ mul₀ (ball z ρ) := by
    intro y hy
    exact ((hm false).1 ((p, 0), y) ⟨⟨hp, h0⟩, hSub hy⟩).comp (f := fun x : P9Pt => ((p, 0), x))
      (analyticAt_const.prod analyticAt_id)
  have hConn := (convex_ball z ρ).isPreconnected
  have hCenter : z ∈ ball z ρ := mem_ball_self hρ
  have hEqPt := hAn.eqOn_of_preconnected_of_eventuallyEq
    (hFlat i j isOpen_ball hFlatSub) hConn hCenter hGerm
  obtain ⟨U, hUo, hzU, _, _, _, hmU, _⟩ :=
    hPhase P a W B hB.1 p (hΩsub hp) i j z hModel hGerm
  have hMGerm : mul₀ =ᶠ[𝓝 z] k5Multiplier i j :=
    Filter.eventually_of_mem (hUo.mem_nhds hzU) fun _ hy => hmU hy
  have hEqM := hStoredMult.eqOn_of_preconnected_of_eventuallyEq
    (fun _ hy => storedUniformZero_flatMultiplier_analytic i j (hFlatSub hy)) hConn hCenter hMGerm
  refine ⟨hEqPt, hEqM, ?_⟩
  intro q hq
  unfold f1ContactSymplect
  have hMult : B.Y p 0 (.multiplier i j false) (f1PhaseToContact q) =
      k5Multiplier i j (f1PhaseToContact q) := hEqM hq.2
  rw [hEqPt hq.2, hMult]

end ProjectiveTwistorEinsteinGerms.Cards

end
