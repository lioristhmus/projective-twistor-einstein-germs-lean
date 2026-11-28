module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_hit_time_jets_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_uniform_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_inverse_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter

open scoped Topology

private theorem tr3_hitTime_jets_abstract (tr2_uniform_remainder : T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_tr2_uniform_remainder)
    (inv : T_6_jet_inverse_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (N : ℕ) {XF XB : ℂ × Z × ℂ → E} {TF TB : ℂ × Z → E} {τF τB : ℂ × Z → ℂ} {z₀ : Z}
    (ℓ : E →L[ℂ] ℂ)
    (hXF : AnalyticAt ℂ XF ((0 : ℂ), z₀, (0 : ℂ)))
    (hXB : AnalyticAt ℂ XB ((0 : ℂ), z₀, (0 : ℂ)))
    (hTF : AnalyticAt ℂ TF ((0 : ℂ), z₀)) (hTB : AnalyticAt ℂ TB ((0 : ℂ), z₀))
    (hτF : AnalyticAt ℂ τF ((0 : ℂ), z₀)) (hτB : AnalyticAt ℂ τB ((0 : ℂ), z₀))
    (hτF0 : τF ((0 : ℂ), z₀) = 0) (hτB0 : τB ((0 : ℂ), z₀) = 0)
    (ha : ℓ (fderiv ℂ XB ((0 : ℂ), z₀, (0 : ℂ)) ((0 : ℂ), (0 : Z), (1 : ℂ))) ≠ 0)
    (XJ : ∀ᶠ w : Z × ℂ in 𝓝 (z₀, (0 : ℂ)), ∀ k ≤ N,
      ampTaylorCoeff (fun ε => XF (ε, w.1, w.2) - XB (ε, w.1, w.2)) k = 0)
    (TJ : ∀ᶠ z in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε => TF (ε, z) - TB (ε, z)) k = 0)
    (hEqF : ∀ᶠ p : ℂ × Z in 𝓝 ((0 : ℂ), z₀), XF (p.1, p.2, τF p) = TF p)
    (hEqB : ∀ᶠ p : ℂ × Z in 𝓝 ((0 : ℂ), z₀), XB (p.1, p.2, τB p) = TB p) :
    ∀ᶠ z in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε => τF (ε, z) - τB (ε, z)) k = 0 := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℂ,
      a = ℓ (fderiv ℂ XB ((0 : ℂ), z₀, (0 : ℂ)) ((0 : ℂ), (0 : Z), (1 : ℂ))) := ⟨_, rfl⟩
  rw [← ha_def] at ha
  have hpos : 0 < ‖a‖ / 2 := by
    have := norm_pos_iff.2 ha
    linarith
  -- uniform remainders of the rays and of the targets
  obtain ⟨r₁, C₁, hr₁, hC₁, hX⟩ := tr2_uniform_remainder coeff series tail N
    (fun q : ℂ × (Z × ℂ) => XF (q.1, q.2.1, q.2.2) - XB (q.1, q.2.1, q.2.2)) (z₀, (0 : ℂ))
    (hXF.sub hXB) XJ
  obtain ⟨r₂, C₂, hr₂, hC₂, hT⟩ := tr2_uniform_remainder coeff series tail N
    (fun q : ℂ × Z => TF q - TB q) z₀ (hTF.sub hTB) TJ
  -- the `u`-derivative of `ℓ ∘ X_B` stays near `a`
  have hD : ContinuousAt (fun p : ℂ × Z × ℂ => ℓ (fderiv ℂ XB p ((0 : ℂ), (0 : Z), (1 : ℂ))))
      ((0 : ℂ), z₀, (0 : ℂ)) :=
    ContinuousAt.comp (g := ℓ) (f := fun p : ℂ × Z × ℂ => fderiv ℂ XB p ((0 : ℂ), (0 : Z), (1 : ℂ)))
      ℓ.continuous.continuousAt (hXB.fderiv.continuousAt.clm_apply continuousAt_const)
  have h0 : ‖ℓ (fderiv ℂ XB ((0 : ℂ), z₀, (0 : ℂ)) ((0 : ℂ), (0 : Z), (1 : ℂ))) - a‖ <
      ‖a‖ / 2 := by
    rw [← ha_def, sub_self, norm_zero]
    exact hpos
  have hlt := (hD.sub continuousAt_const).norm.tendsto.eventually (eventually_lt_nhds h0)
  obtain ⟨η, hη, hηS⟩ := Metric.eventually_nhds_iff_ball.1 (hXB.eventually_analyticAt.and hlt)
  have hinvL : ∀ δ : ℝ, δ < η → ∀ (ε : ℂ) (z : Z), ‖ε‖ < η → ‖z - z₀‖ < η →
      ∀ u ∈ Metric.closedBall (0 : ℂ) δ, ∀ v ∈ Metric.closedBall (0 : ℂ) δ,
        ‖a‖ / 2 * ‖u - v‖ ≤ ‖ℓ (XB (ε, z, u)) - ℓ (XB (ε, z, v))‖ := by
    intro δ hδ ε z hε hz u hu v hv
    have hmem : ∀ w ∈ Metric.closedBall (0 : ℂ) δ,
        ((ε, z, w) : ℂ × Z × ℂ) ∈ Metric.ball ((0 : ℂ), z₀, (0 : ℂ)) η := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm]
      exact max_lt hε (max_lt hz (lt_of_le_of_lt hw hδ))
    have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) δ,
        HasDerivWithinAt (fun w' : ℂ => ℓ (XB (ε, z, w')) - a * w')
          (ℓ (fderiv ℂ XB (ε, z, w) ((0 : ℂ), (0 : Z), (1 : ℂ))) - a)
          (Metric.closedBall (0 : ℂ) δ) w := by
      intro w hw
      have hp : HasDerivAt (fun w' : ℂ => ((ε, z, w') : ℂ × Z × ℂ)) ((0 : ℂ), (0 : Z), (1 : ℂ))
          w := (hasDerivAt_const w ε).prodMk ((hasDerivAt_const w z).prodMk (hasDerivAt_id w))
      have hF : HasFDerivAt XB (fderiv ℂ XB (ε, z, w)) (ε, z, w) :=
        (hηS _ (hmem w hw)).1.differentiableAt.hasFDerivAt
      have hX1 : HasDerivAt (fun w' : ℂ => XB (ε, z, w'))
          (fderiv ℂ XB (ε, z, w) ((0 : ℂ), (0 : Z), (1 : ℂ))) w :=
        hF.comp_hasDerivAt w hp
      have hX2 : HasDerivAt (fun w' : ℂ => ℓ (XB (ε, z, w')))
          (ℓ (fderiv ℂ XB (ε, z, w) ((0 : ℂ), (0 : Z), (1 : ℂ)))) w :=
        ℓ.hasFDerivAt.comp_hasDerivAt w hX1
      have hX3 : HasDerivAt (fun w' : ℂ => a * w') a w := by
        simpa using (hasDerivAt_id w).const_mul a
      exact (hX2.sub hX3).hasDerivWithinAt
    have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) δ,
        ‖ℓ (fderiv ℂ XB (ε, z, w) ((0 : ℂ), (0 : Z), (1 : ℂ))) - a‖ ≤ ‖a‖ / 2 :=
      fun w hw => (hηS _ (hmem w hw)).2.le
    have key := (convex_closedBall (0 : ℂ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound hv hu
    beta_reduce at key
    have heq : a * (u - v) = (ℓ (XB (ε, z, u)) - ℓ (XB (ε, z, v))) -
        ((ℓ (XB (ε, z, u)) - a * u) - (ℓ (XB (ε, z, v)) - a * v)) := by
      ring
    have h1 : ‖a * (u - v)‖ ≤ ‖ℓ (XB (ε, z, u)) - ℓ (XB (ε, z, v))‖ +
        ‖(ℓ (XB (ε, z, u)) - a * u) - (ℓ (XB (ε, z, v)) - a * v)‖ := by
      rw [heq]
      exact norm_sub_le _ _
    rw [norm_mul] at h1
    have h2 : ‖a‖ * ‖u - v‖ = 2 * (‖a‖ / 2 * ‖u - v‖) := by
      ring
    linarith
  -- a closed disc for the hit times, and a box where everything holds
  obtain ⟨δ, hδ, hδη, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ δ < r₁ :=
    ⟨min η r₁ / 2, half_pos (lt_min hη hr₁),
      by have := lt_min hη hr₁; linarith [min_le_left η r₁],
      by have := lt_min hη hr₁; linarith [min_le_right η r₁]⟩
  have hτFs : ∀ᶠ p : ℂ × Z in 𝓝 ((0 : ℂ), z₀), ‖τF p‖ < δ :=
    hτF.continuousAt.norm.tendsto.eventually
      (eventually_lt_nhds (by rw [hτF0, norm_zero]; exact hδ))
  have hτBs : ∀ᶠ p : ℂ × Z in 𝓝 ((0 : ℂ), z₀), ‖τB p‖ < δ :=
    hτB.continuousAt.norm.tendsto.eventually
      (eventually_lt_nhds (by rw [hτB0, norm_zero]; exact hδ))
  obtain ⟨r₀, hr₀, hr₀S⟩ := Metric.eventually_nhds_iff_ball.1
    (hτF.eventually_analyticAt.and (hτB.eventually_analyticAt.and
      (hτFs.and (hτBs.and (hEqF.and hEqB)))))
  obtain ⟨r, hr, hrr₀, hrr₁, hrr₂, hrη⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ η :=
    ⟨min (min r₀ r₁) (min r₂ η), lt_min (lt_min hr₀ hr₁) (lt_min hr₂ hη),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hgood : ∀ ε ∈ Metric.ball (0 : ℂ) r,
      AnalyticAt ℂ τF (ε, z) ∧ AnalyticAt ℂ τB (ε, z) ∧ ‖τF (ε, z)‖ < δ ∧ ‖τB (ε, z)‖ < δ ∧
        XF (ε, z, τF (ε, z)) = TF (ε, z) ∧ XB (ε, z, τB (ε, z)) = TB (ε, z) := by
    intro ε hε
    rw [Metric.mem_ball, dist_zero_right] at hε
    have hm : ((ε, z) : ℂ × Z) ∈ Metric.ball ((0 : ℂ), z₀) r₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_eq_norm]
      exact max_lt (lt_of_lt_of_le hε hrr₀) (lt_of_lt_of_le hz hrr₀)
    exact hr₀S _ hm
  refine inv ℂ N (fun q : ℂ × ℂ => ℓ (XF (q.1, z, q.2) - TF (q.1, z)))
    (fun q : ℂ × ℂ => ℓ (XB (q.1, z, q.2) - TB (q.1, z)))
    (fun ε => τF (ε, z)) (fun ε => τB (ε, z)) (Metric.closedBall (0 : ℂ) δ) r (‖a‖ / 2)
    (‖ℓ‖ * (C₁ + C₂)) hr hpos ?_ ?_ ?_ ?_ ?_
  · intro ε hε u hu
    have hε' : ‖ε‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hε
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hzu : ((z, u) : Z × ℂ) ∈ Metric.ball (z₀, (0 : ℂ)) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_eq_norm]
      exact max_lt (lt_of_lt_of_le hz hrr₁) (lt_of_le_of_lt hu hδr)
    have e1 : ‖XF (ε, z, u) - XB (ε, z, u)‖ ≤ C₁ * ‖ε‖ ^ (N + 1) :=
      hX ε (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hε' hrr₁) (z, u) hzu
    have e2 : ‖TF (ε, z) - TB (ε, z)‖ ≤ C₂ * ‖ε‖ ^ (N + 1) :=
      hT ε (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hε' hrr₂) z
        (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hz hrr₂)
    show ‖ℓ (XF (ε, z, u) - TF (ε, z)) - ℓ (XB (ε, z, u) - TB (ε, z))‖ ≤
      ‖ℓ‖ * (C₁ + C₂) * ‖ε‖ ^ (N + 1)
    have hre : (XF (ε, z, u) - TF (ε, z)) - (XB (ε, z, u) - TB (ε, z)) =
        (XF (ε, z, u) - XB (ε, z, u)) - (TF (ε, z) - TB (ε, z)) := by
      abel
    rw [← map_sub, hre]
    calc ‖ℓ ((XF (ε, z, u) - XB (ε, z, u)) - (TF (ε, z) - TB (ε, z)))‖
        ≤ ‖ℓ‖ * ‖(XF (ε, z, u) - XB (ε, z, u)) - (TF (ε, z) - TB (ε, z))‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * (C₁ * ‖ε‖ ^ (N + 1) + C₂ * ‖ε‖ ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add e1 e2)) (norm_nonneg ℓ)
      _ = ‖ℓ‖ * (C₁ + C₂) * ‖ε‖ ^ (N + 1) := by ring
  · intro ε hε u hu v hv
    have hε' : ‖ε‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hε
    have key := hinvL δ hδη ε z (lt_of_lt_of_le hε' hrη) (lt_of_lt_of_le hz hrη) u hu v hv
    show ‖a‖ / 2 * ‖u - v‖ ≤ ‖ℓ (XB (ε, z, u) - TB (ε, z)) - ℓ (XB (ε, z, v) - TB (ε, z))‖
    have hre : ℓ (XB (ε, z, u) - TB (ε, z)) - ℓ (XB (ε, z, v) - TB (ε, z)) =
        ℓ (XB (ε, z, u)) - ℓ (XB (ε, z, v)) := by
      rw [map_sub, map_sub]
      ring
    rw [hre]
    exact key
  · intro ε hε
    exact (AnalyticAt.comp (g := τF) (f := fun e : ℂ => (e, z)) (hgood ε hε).1
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  · intro ε hε
    exact (AnalyticAt.comp (g := τB) (f := fun e : ℂ => (e, z)) (hgood ε hε).2.1
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  · intro ε hε
    obtain ⟨-, -, h1, h2, h3, h4⟩ := hgood ε hε
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact h1.le
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact h2.le
    · show ℓ (XF (ε, z, τF (ε, z)) - TF (ε, z)) = ℓ (XB (ε, z, τB (ε, z)) - TB (ε, z))
      rw [h3, h4, sub_self, sub_self]

/-- The card `T_6_3_tr3_hit_time_jets_abstract`. -/
theorem S_6_3_tr3_hit_time_jets_abstract_v1
    (h1 : T_6_3_tr2_uniform_remainder)
    (h2 : T_6_jet_inverse_congruent)
    (h3 : T_6_3_taylor_coeff_bound)
    (h4 : T_6_3_taylor_hasSum)
    (h5 : T_6_3_geometric_tail) :
    T_6_3_tr3_hit_time_jets_abstract := by
  unfold T_6_3_tr3_hit_time_jets_abstract
  intro Z E x_7 x_8 x_9 x_10 x_11 N XF XB TF TB τF τB z₀ ℓ hXF hXB hTF hTB hτF hτB hτF0 hτB0 ha XJ TJ hEqF hEqB
  exact @tr3_hitTime_jets_abstract (fun _ _ _ => h1) h2 h3 h4 h5 Z E x_7 x_8 x_9 x_10 x_11 N XF XB TF TB τF τB z₀ ℓ hXF hXB hTF hTB hτF hτB hτF0 hτB0 ha XJ TJ hEqF hEqB

end ProjectiveTwistorEinsteinGerms.Cards
