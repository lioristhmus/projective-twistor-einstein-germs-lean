module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# Proof solution for `T_6_2_an20_clock1` (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

private theorem s_an14_paramInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (u : E × ℂ → ℂ)
    (h : E → ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (Ω ×ˢ ball (0 : ℂ) ρ))
    (h0 : ∀ p ∈ Ω, u (p, 0) = 0)
    (hd : ∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => u (p, s)) (h p t) t)
    (hb : ∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h p t - 1‖ ≤ 1 / 2) :
    ∃ T : E × ℂ → ℂ, AnalyticOnNhd ℂ T (Ω ×ˢ ball (0 : ℂ) (ρ / 2)) ∧
      (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2),
        T (p, w) ∈ ball (0 : ℂ) ρ ∧ u (p, T (p, w)) = w) ∧
      (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2), ∀ t ∈ ball (0 : ℂ) ρ,
        u (p, t) = w → t = T (p, w)) ∧
      (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) (ρ / 3),
        u (p, t) ∈ ball (0 : ℂ) (ρ / 2) ∧ T (p, u (p, t)) = t) ∧
      ∀ p ∈ Ω, ∀ t₁ ∈ ball (0 : ℂ) ρ, ∀ t₂ ∈ ball (0 : ℂ) ρ,
        ‖t₁ - t₂‖ ≤ 2 * ‖u (p, t₁) - u (p, t₂)‖ := by
  have lip : ∀ p ∈ Ω, ∀ t₁ ∈ ball (0 : ℂ) ρ, ∀ t₂ ∈ ball (0 : ℂ) ρ,
      ‖(u (p, t₁) - t₁) - (u (p, t₂) - t₂)‖ ≤ 1 / 2 * ‖t₁ - t₂‖ := by
    intro p hp t₁ h₁ t₂ h₂
    exact (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => u (p, s) - s) (f' := fun s => h p s - 1) (C := 1 / 2)
      (fun s hs => ((hd p hp s hs).sub (hasDerivAt_id' s)).hasDerivWithinAt)
      (fun s hs => hb p hp s hs) h₂ h₁
  have low : ∀ p ∈ Ω, ∀ t₁ ∈ ball (0 : ℂ) ρ, ∀ t₂ ∈ ball (0 : ℂ) ρ,
      ‖t₁ - t₂‖ ≤ 2 * ‖u (p, t₁) - u (p, t₂)‖ := by
    intro p hp t₁ h₁ t₂ h₂
    have e1 := lip p hp t₁ h₁ t₂ h₂
    have e2 : ‖t₁ - t₂‖ ≤
        ‖u (p, t₁) - u (p, t₂)‖ + ‖(u (p, t₁) - t₁) - (u (p, t₂) - t₂)‖ := by
      calc ‖t₁ - t₂‖ =
            ‖(u (p, t₁) - u (p, t₂)) - ((u (p, t₁) - t₁) - (u (p, t₂) - t₂))‖ := by
              congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have up : ∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖u (p, t)‖ ≤ 3 / 2 * ‖t‖ := by
    intro p hp t ht
    have e1 := lip p hp t ht 0 (mem_ball_self hρ)
    simp only [h0 p hp, sub_zero] at e1
    calc ‖u (p, t)‖ = ‖(u (p, t) - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖u (p, t) - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ 3 / 2 * ‖t‖ := by linarith
  have ex : ∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2), ∃ t ∈ ball (0 : ℂ) ρ, u (p, t) = w := by
    intro p hp w hw
    rw [mem_ball_zero_iff] at hw
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ρ / 2 + ‖w‖ := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by have := norm_nonneg w; linarith
    have hsρ : s < ρ := by linarith
    have sub : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) ρ := closedBall_subset_ball hsρ
    let K : NNReal := ⟨1 / 2, by norm_num⟩
    have hK : (K : ℝ) = 1 / 2 := rfl
    have approx : ApproximatesLinearOn (fun t => u (p, t)) (ContinuousLinearMap.id ℂ ℂ)
        (closedBall (0 : ℂ) s) K := by
      intro x hx y hy
      have e1 := lip p hp x (sub hx) y (sub hy)
      calc ‖u (p, x) - u (p, y) - (ContinuousLinearMap.id ℂ ℂ) (x - y)‖
          = ‖(u (p, x) - x) - (u (p, y) - y)‖ := by
            rw [ContinuousLinearMap.id_apply]
            congr 1
            ring
        _ ≤ 1 / 2 * ‖x - y‖ := e1
        _ = K * ‖x - y‖ := by rw [hK]
    let inv : (ContinuousLinearMap.id ℂ ℂ).NonlinearRightInverse :=
      ⟨fun y => y, 1, fun y => by rw [NNReal.coe_one, one_mul], fun _ => rfl⟩
    have surj := approx.surjOn_closedBall_of_nonlinearRightInverse (b := (0 : ℂ)) inv hs0
      subset_rfl
    have hinv : (inv.nnnorm : ℝ) = 1 := NNReal.coe_one
    have hw' : w ∈ closedBall (u (p, 0)) (((inv.nnnorm : ℝ)⁻¹ - (K : ℝ)) * s) := by
      rw [hinv, hK, inv_one, mem_closedBall, h0 p hp, dist_zero_right]
      linarith
    obtain ⟨t, ht, htw⟩ := surj hw'
    exact ⟨t, sub ht, htw⟩
  let T : E × ℂ → ℂ := fun q =>
    Classical.epsilon fun t => t ∈ ball (0 : ℂ) ρ ∧ u (q.1, t) = q.2
  have spec : ∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2),
      T (p, w) ∈ ball (0 : ℂ) ρ ∧ u (p, T (p, w)) = w := by
    intro p hp w hw
    obtain ⟨t, ht, htw⟩ := ex p hp w hw
    exact Classical.epsilon_spec
      (p := fun t => t ∈ ball (0 : ℂ) ρ ∧ u ((p, w).1, t) = (p, w).2) ⟨t, ht, htw⟩
  have specQ : ∀ q ∈ Ω ×ˢ ball (0 : ℂ) (ρ / 2), T q ∈ ball (0 : ℂ) ρ ∧ u (q.1, T q) = q.2 :=
    fun q hq => spec q.1 hq.1 q.2 hq.2
  have uniq : ∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2), ∀ t ∈ ball (0 : ℂ) ρ,
      u (p, t) = w → t = T (p, w) := by
    intro p hp w hw t ht htw
    obtain ⟨hT, hTw⟩ := spec p hp w hw
    have e1 := low p hp t ht (T (p, w)) hT
    rw [htw, hTw, sub_self, norm_zero, mul_zero] at e1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e1)
  have round : ∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) (ρ / 3),
      u (p, t) ∈ ball (0 : ℂ) (ρ / 2) ∧ T (p, u (p, t)) = t := by
    intro p hp t ht
    have ht' : t ∈ ball (0 : ℂ) ρ := ball_subset_ball (by linarith) ht
    have hu' : u (p, t) ∈ ball (0 : ℂ) (ρ / 2) := by
      have e1 := up p hp t ht'
      rw [mem_ball_zero_iff] at ht ⊢
      linarith
    exact ⟨hu', (uniq p hp _ hu' t ht' rfl).symm⟩
  have hD : IsOpen (Ω ×ˢ ball (0 : ℂ) (ρ / 2)) := hΩ.prod isOpen_ball
  have cont : ∀ a ∈ Ω ×ˢ ball (0 : ℂ) (ρ / 2), ContinuousAt T a := by
    intro a ha
    obtain ⟨hTa, hTaw⟩ := specQ a ha
    have hcu : ContinuousAt u (a.1, T a) := (hu (a.1, T a) ⟨ha.1, hTa⟩).continuousAt
    have h1 : ContinuousAt (fun q : E × ℂ => u (q.1, T a)) a :=
      ContinuousAt.comp (g := u) (f := fun q : E × ℂ => (q.1, T a)) hcu
        (continuousAt_fst.prodMk continuousAt_const)
    have hφ : ContinuousAt (fun q : E × ℂ => 2 * ‖q.2 - u (q.1, T a)‖) a :=
      continuousAt_const.mul (continuousAt_snd.sub h1).norm
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hφδ⟩ := Metric.continuousAt_iff.mp hφ ε hε
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hD a ha
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro q hq
    have hqD : q ∈ Ω ×ˢ ball (0 : ℂ) (ρ / 2) := hball (lt_of_lt_of_le hq (min_le_right _ _))
    have e1 : dist (2 * ‖q.2 - u (q.1, T a)‖) (2 * ‖a.2 - u (a.1, T a)‖) < ε :=
      hφδ (lt_of_lt_of_le hq (min_le_left _ _))
    rw [hTaw, sub_self, norm_zero, mul_zero, dist_zero_right, Real.norm_eq_abs] at e1
    obtain ⟨hTq, hTqw⟩ := specQ q hqD
    have e2 := low q.1 hqD.1 (T q) hTq (T a) hTa
    rw [hTqw] at e2
    have e3 := le_abs_self (2 * ‖q.2 - u (q.1, T a)‖)
    rw [dist_eq_norm]
    linarith
  have ana : ∀ a ∈ Ω ×ˢ ball (0 : ℂ) (ρ / 2), AnalyticAt ℂ T a := by
    intro a ha
    obtain ⟨hTa, hTaw⟩ := specQ a ha
    have hua : AnalyticAt ℂ u (a.1, T a) := hu (a.1, T a) ⟨ha.1, hTa⟩
    obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt u L (a.1, T a) := ⟨_, hua.differentiableAt.hasFDerivAt⟩
    have hcurve : HasFDerivAt (fun s : ℂ => ((a.1, s) : E × ℂ))
        (ContinuousLinearMap.inr ℂ E ℂ) (T a) := hasFDerivAt_prodMk_right a.1 (T a)
    have hcomp : HasDerivAt (fun s : ℂ => u (a.1, s)) (L (0, 1)) (T a) :=
      (hL.comp (T a) hcurve).hasDerivAt
    have hc : h a.1 (T a) = L (0, 1) := (hd a.1 ha.1 (T a) hTa).unique hcomp
    have hc0 : L (0, 1) ≠ 0 := by
      rw [← hc]
      intro hz
      have e1 := hb a.1 ha.1 (T a) hTa
      rw [hz, zero_sub, norm_neg, norm_one] at e1
      norm_num at e1
    have split : ∀ (v : E) (s : ℂ), L (v, s) = L (v, 0) + s * L (0, 1) := by
      intro v s
      have e : ((v, s) : E × ℂ) = (v, 0) + s • ((0 : E), (1 : ℂ)) := by
        ext <;> simp
      rw [e, map_add, map_smul, smul_eq_mul]
    have inv1 : (L (0, 1))⁻¹ * L (0, 1) = 1 := inv_mul_cancel₀ hc0
    let Lf : (E × ℂ) →L[ℂ] (E × ℂ) := (ContinuousLinearMap.fst ℂ E ℂ).prod L
    let M : (E × ℂ) →L[ℂ] (E × ℂ) := (ContinuousLinearMap.fst ℂ E ℂ).prod
      ((L (0, 1))⁻¹ • (ContinuousLinearMap.snd ℂ E ℂ -
        L.comp ((ContinuousLinearMap.inl ℂ E ℂ).comp (ContinuousLinearMap.fst ℂ E ℂ))))
    have Mapp : ∀ (v : E) (ω : ℂ), M (v, ω) = (v, (L (0, 1))⁻¹ * (ω - L (v, 0))) :=
      fun _ _ => rfl
    have Lfapp : ∀ (v : E) (s : ℂ), Lf (v, s) = (v, L (v, s)) := fun _ _ => rfl
    have left : Function.LeftInverse M Lf := by
      rintro ⟨v, s⟩
      rw [Lfapp, Mapp, split v s]
      congr 1
      linear_combination s * inv1
    have right : Function.RightInverse M Lf := by
      rintro ⟨v, ω⟩
      rw [Mapp, Lfapp, split v]
      congr 1
      linear_combination (ω - L (v, 0)) * inv1
    let e : (E × ℂ) ≃L[ℂ] (E × ℂ) := ContinuousLinearEquiv.equivOfInverse Lf M left right
    have he : (e : (E × ℂ) →L[ℂ] (E × ℂ)) = Lf := ContinuousLinearMap.ext fun _ => rfl
    let Ψ : E × ℂ → E × ℂ := fun q => (q.1, u q)
    let g : E × ℂ → E × ℂ := fun q => (q.1, T q)
    have hΨ : HasFDerivAt Ψ (e : (E × ℂ) →L[ℂ] (E × ℂ)) (g a) := by
      rw [he]
      exact hasFDerivAt_fst.prodMk hL
    have anaΨ : AnalyticAt ℂ Ψ (g a) := analyticAt_fst.prod hua
    have strict : HasStrictFDerivAt Ψ (e : (E × ℂ) →L[ℂ] (E × ℂ)) (g a) :=
      hΨ.fderiv ▸ anaΨ.hasStrictFDerivAt
    let ep := strict.toOpenPartialHomeomorph Ψ
    have mem : g a ∈ ep.source := strict.mem_toOpenPartialHomeomorph_source
    have back : AnalyticAt ℂ ep.symm (Ψ (g a)) := ep.analyticAt_symm' mem anaΨ hΨ.fderiv
    have hΨg : Ψ (g a) = a := Prod.ext rfl hTaw
    rw [hΨg] at back
    have hg : ContinuousAt g a := continuousAt_fst.prodMk (cont a ha)
    have near : ep.symm =ᶠ[𝓝 a] g := by
      have hsrc : ∀ᶠ y in 𝓝 a, g y ∈ ep.source :=
        hg.preimage_mem_nhds (ep.open_source.mem_nhds mem)
      filter_upwards [hsrc, hD.mem_nhds ha] with y hy hyD
      have e1 : Ψ (g y) = y := Prod.ext rfl (specQ y hyD).2
      calc ep.symm y = ep.symm (Ψ (g y)) := by rw [e1]
        _ = g y := ep.left_inv hy
    exact AnalyticAt.comp (g := Prod.snd) (f := g) analyticAt_snd (back.congr near)
  exact ⟨T, ana, spec, uniq, round, low⟩

private theorem s_an18_clock (star : T_holo_star_primitive) (osgood : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hb : ∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (p, t) - 1‖ ≤ 1 / 2) :
    AnalyticOnNhd ℂ (an18Clock h) (Ω ×ˢ ball (0 : ℂ) ρ) ∧
    (∀ p ∈ Ω, an18Clock h (p, 0) = 0) ∧
    (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      HasDerivAt (fun s => an18Clock h (p, s)) (h (p, t)) t) ∧
    (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖an18Clock h (p, t)‖ ≤ 3 / 2 * ‖t‖) ∧
    ∃ T : E × ℂ → ℂ, AnalyticOnNhd ℂ T (Ω ×ˢ ball (0 : ℂ) (ρ / 2)) ∧
      (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2),
        T (p, w) ∈ ball (0 : ℂ) ρ ∧ an18Clock h (p, T (p, w)) = w) ∧
      (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2), ∀ t ∈ ball (0 : ℂ) ρ,
        an18Clock h (p, t) = w → t = T (p, w)) ∧
      (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) (ρ / 3),
        an18Clock h (p, t) ∈ ball (0 : ℂ) (ρ / 2) ∧ T (p, an18Clock h (p, t)) = t) ∧
      ∀ p ∈ Ω, ∀ t₁ ∈ ball (0 : ℂ) ρ, ∀ t₂ ∈ ball (0 : ℂ) ρ,
        ‖t₁ - t₂‖ ≤ 2 * ‖an18Clock h (p, t₁) - an18Clock h (p, t₂)‖ := by
  have hopen : IsOpen (Ω ×ˢ ball (0 : ℂ) ρ) := hΩ.prod isOpen_ball
  have hstar : ∀ q ∈ Ω ×ˢ ball (0 : ℂ) ρ, ∀ σ : ℝ, σ ∈ Icc (0 : ℝ) 1 →
      (q.1, (σ : ℂ) * q.2) ∈ Ω ×ˢ ball (0 : ℂ) ρ := by
    intro q hq σ hσ
    refine ⟨hq.1, ?_⟩
    have hq2 : ‖q.2‖ < ρ := mem_ball_zero_iff.mp hq.2
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    calc σ * ‖q.2‖ ≤ 1 * ‖q.2‖ := mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
      _ = ‖q.2‖ := one_mul _
      _ < ρ := hq2
  obtain ⟨hdiff, hder⟩ := star E (Ω ×ˢ ball (0 : ℂ) ρ) h hopen hstar hh
  have han : AnalyticOnNhd ℂ (an18Clock h) (Ω ×ˢ ball (0 : ℂ) ρ) :=
    osgood (E × ℂ) _ (an18Clock h) hopen hdiff
  have h0 : ∀ p ∈ Ω, an18Clock h (p, 0) = 0 := by
    intro p _
    simp [an18Clock]
  have hd : ∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      HasDerivAt (fun s => an18Clock h (p, s)) (h (p, t)) t :=
    fun p hp t ht => hder (p, t) ⟨hp, ht⟩
  have hbound : ∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖an18Clock h (p, t)‖ ≤ 3 / 2 * ‖t‖ := by
    intro p hp t ht
    have hle : ∀ s ∈ ball (0 : ℂ) ρ, ‖h (p, s)‖ ≤ 3 / 2 := by
      intro s hs
      have e1 := hb p hp s hs
      calc ‖h (p, s)‖ = ‖(h (p, s) - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖h (p, s) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 := by rw [norm_one]; linarith
        _ = 3 / 2 := by norm_num
    have key := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => an18Clock h (p, s)) (f' := fun s => h (p, s)) (C := 3 / 2)
      (fun s hs => (hd p hp s hs).hasDerivWithinAt) hle (mem_ball_self hρ) ht
    simpa [h0 p hp] using key
  obtain ⟨T, hT⟩ := s_an14_paramInverse hΩ hρ (an18Clock h) (fun p t => h (p, t)) han h0 hd hb
  exact ⟨han, h0, hd, hbound, T, hT⟩

/-- Proof of `T_6_2_an20_clock1` from `T_holo_star_primitive` and `T_holo_osgood`. -/
theorem S_6_2_an20_clock1_v1 (star : T_holo_star_primitive) (osgood : T_holo_osgood) :
    T_6_2_an20_clock1 := by
  intro f ρ hρ hf hb
  set h : ℂ × ℂ → ℂ := fun q => f q.2
  have hh : DifferentiableOn ℂ h (univ ×ˢ ball (0 : ℂ) ρ) :=
    hf.comp differentiableOn_snd (fun q hq => hq.2)
  have hb' : ∀ p ∈ (univ : Set ℂ), ∀ t ∈ ball (0 : ℂ) ρ, ‖h (p, t) - 1‖ ≤ 1 / 2 :=
    fun _ _ t ht => hb t ht
  obtain ⟨_, h0, hd, hbound, T, hTan, hT1, hTuniq, hT3, _⟩ :=
    s_an18_clock star osgood isOpen_univ hρ h hh hb'
  have hc : ∀ t, an18Clock h (0, t) = an20Clock1 f t := fun _ => rfl
  have hinv : ∀ v ∈ ball (0 : ℂ) (ρ / 2), an20ClockInv1 f ρ v = T (0, v) := by
    intro v hv
    have hex : ∃ t ∈ ball (0 : ℂ) ρ, an20Clock1 f t = v :=
      ⟨T (0, v), (hT1 0 (mem_univ _) v hv).1, by rw [← hc]; exact (hT1 0 (mem_univ _) v hv).2⟩
    unfold an20ClockInv1
    split
    · rename_i h'
      exact hTuniq 0 (mem_univ _) v hv _ h'.choose_spec.1 (by rw [hc]; exact h'.choose_spec.2)
    · rename_i h'
      exact absurd hex h'
  refine ⟨by rw [← hc]; exact h0 0 (mem_univ _), fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
  · have e : (fun s => an18Clock h (0, s)) = an20Clock1 f := funext hc
    have := hd 0 (mem_univ _) t ht
    rw [e] at this
    exact this
  · rw [← hc]
    exact hbound 0 (mem_univ _) t ht
  · intro v hv
    have h1 : AnalyticAt ℂ T ((0 : ℂ), v) := hTan (0, v) ⟨mem_univ _, hv⟩
    have h2 : AnalyticAt ℂ (fun w : ℂ => ((0 : ℂ), w)) v := analyticAt_const.prod analyticAt_id
    have hA : AnalyticAt ℂ (fun w : ℂ => T (0, w)) v := AnalyticAt.comp_of_eq h1 h2 rfl
    have hev : (fun w : ℂ => T (0, w)) =ᶠ[𝓝 v] an20ClockInv1 f ρ := by
      filter_upwards [isOpen_ball.mem_nhds hv] with w hw
      exact (hinv w hw).symm
    exact hA.congr hev
  · intro v hv
    rw [hinv v hv, ← hc]
    exact hT1 0 (mem_univ _) v hv
  · intro t ht
    obtain ⟨hm, he⟩ := hT3 0 (mem_univ _) t ht
    rw [hc] at hm he
    refine ⟨hm, ?_⟩
    rw [hinv _ hm]
    exact he

end ProjectiveTwistorEinsteinGerms.Cards
