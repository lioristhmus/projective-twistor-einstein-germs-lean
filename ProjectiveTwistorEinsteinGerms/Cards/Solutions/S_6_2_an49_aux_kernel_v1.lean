module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_aux_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_sky_screen_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_2_an49_aux_kernel` (Section 6.2, Supplier #5)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section AuxDensity

open Set Metric Filter FixedTangent CoordinateFields
open scoped Topology

private theorem an14_paramInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (u : E × ℂ → ℂ) (h : E → ℂ → ℂ)
    (hu : AnalyticOnNhd ℂ u (Ω ×ˢ ball (0 : ℂ) ρ))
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
    have key := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => u (p, s) - s) (f' := fun s => h p s - 1) (C := 1 / 2)
      (fun s hs => ((hd p hp s hs).sub (hasDerivAt_id' s)).hasDerivWithinAt)
      (fun s hs => hb p hp s hs) h₂ h₁
    exact key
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
    have r : AnalyticAt ℂ (fun q : E × ℂ => (g q).2) a :=
      AnalyticAt.comp (g := Prod.snd) (f := g) analyticAt_snd (back.congr near)
    exact r
  exact ⟨T, ana, spec, uniq, round, low⟩

private theorem an27_auxMetric_trace {B : Matrix Index Index ℂ} (hB : B.det ≠ 0) {σ : ℂ}
    (hσ : σ ≠ 0)
    (ht : 4 * σ ^ 2 = ∑ i : Index, ∑ j : Index, FixedTangent.metric i j * (B⁻¹) i j) :
    (σ ^ 2 • B).det ≠ 0 ∧
    (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * ((σ ^ 2 • B)⁻¹) i j) = 4 ∧
    ∀ ell : Index → ℂ, dotProduct ell (((σ ^ 2 • B)⁻¹).mulVec ell) =
      (σ ^ 2)⁻¹ * dotProduct ell ((B⁻¹).mulVec ell) := by
  have h2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have e : (σ ^ 2 • B)⁻¹ = (σ ^ 2)⁻¹ • B⁻¹ :=
    Matrix.inv_smul' B (Units.mk0 (σ ^ 2) h2) (isUnit_iff_ne_zero.mpr hB)
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ h2) hB
  · rw [e]
    simp only [Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ (σ ^ 2)⁻¹, ← Finset.mul_sum]
    rw [← ht, ← mul_assoc, mul_comm _ (4 : ℂ), mul_assoc, inv_mul_cancel₀ h2, mul_one]
  · intro ell
    rw [e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem an27_sqrtBranch {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℂ}
    {S : Set E} (ht : AnalyticOnNhd ℂ t S) (hb : ∀ x ∈ S, ‖t x / 4 - 1‖ < 1 / 2) :
    ∃ σ : E → ℂ, AnalyticOnNhd ℂ σ S ∧
      ∀ x ∈ S, 4 * σ x ^ 2 = t x ∧ σ x ≠ 0 ∧ (t x = 4 → σ x = 1) := by
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hu : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => q.2 + q.2 * q.2 * (1 / 2))
      ((Set.univ : Set ℂ) ×ˢ Metric.ball (0 : ℂ) (1 / 2)) := fun q _ =>
    analyticAt_snd.add ((analyticAt_snd.mul analyticAt_snd).mul analyticAt_const)
  have hd : ∀ p ∈ (Set.univ : Set ℂ), ∀ s ∈ Metric.ball (0 : ℂ) (1 / 2),
      HasDerivAt (fun s' => (fun q : ℂ × ℂ => q.2 + q.2 * q.2 * (1 / 2)) (p, s')) (1 + s) s := by
    intro p _ s _
    have h := (hasDerivAt_id' s).add (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).mul_const
      (1 / 2 : ℂ))
    have h' : HasDerivAt (fun s' : ℂ => s' + s' * s' * (1 / 2)) (1 + s) s := by
      convert h using 1
      ring
    exact h'
  have hbd : ∀ p ∈ (Set.univ : Set ℂ), ∀ s ∈ Metric.ball (0 : ℂ) (1 / 2),
      ‖(fun (_ : ℂ) (s : ℂ) => 1 + s) p s - 1‖ ≤ 1 / 2 := by
    intro p _ s hs
    show ‖1 + s - 1‖ ≤ 1 / 2
    rw [add_sub_cancel_left]
    exact le_of_lt (mem_ball_zero_iff.mp hs)
  obtain ⟨T, hTa, hTinv, hTu, _, _⟩ := an14_paramInverse isOpen_univ hρ
    (fun q : ℂ × ℂ => q.2 + q.2 * q.2 * (1 / 2)) (fun _ s => 1 + s) hu
    (fun p _ => by simp) hd hbd
  have hw : ∀ x ∈ S, (t x * (1 / 4) - 1) * (1 / 2) ∈ Metric.ball (0 : ℂ) (1 / 2 / 2) := by
    intro x hx
    have e : (t x * (1 / 4) - 1) * (1 / 2) = (t x / 4 - 1) / 2 := by ring
    rw [mem_ball_zero_iff, e, norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have := hb x hx
    linarith
  refine ⟨fun x => 1 + T (0, (t x * (1 / 4) - 1) * (1 / 2)), ?_, ?_⟩
  · intro x hx
    have hin : AnalyticAt ℂ (fun y => ((0 : ℂ), (t y * (1 / 4) - 1) * (1 / 2))) x :=
      analyticAt_const.prod ((((ht x hx).mul analyticAt_const).sub analyticAt_const).mul
        analyticAt_const)
    have hT : AnalyticAt ℂ T ((0 : ℂ), (t x * (1 / 4) - 1) * (1 / 2)) :=
      hTa _ ⟨Set.mem_univ _, hw x hx⟩
    exact analyticAt_const.add
      (AnalyticAt.comp (g := T) (f := fun y => ((0 : ℂ), (t y * (1 / 4) - 1) * (1 / 2))) hT hin)
  · intro x hx
    obtain ⟨hTb, hTe⟩ := hTinv 0 (Set.mem_univ _) _ (hw x hx)
    have hTe' : T (0, (t x * (1 / 4) - 1) * (1 / 2)) +
        T (0, (t x * (1 / 4) - 1) * (1 / 2)) * T (0, (t x * (1 / 4) - 1) * (1 / 2)) * (1 / 2) =
        (t x * (1 / 4) - 1) * (1 / 2) := hTe
    refine ⟨?_, ?_, ?_⟩
    · linear_combination 8 * hTe'
    · intro h0
      have hT1 : T (0, (t x * (1 / 4) - 1) * (1 / 2)) = -1 := by linear_combination h0
      have hn := mem_ball_zero_iff.mp hTb
      rw [hT1, norm_neg, norm_one] at hn
      norm_num at hn
    · intro h4
      have hw0 : (t x * (1 / 4) - 1) * (1 / 2) = 0 := by rw [h4]; ring
      have h00 : (0 : ℂ) = T (0, 0) :=
        hTu 0 (Set.mem_univ _) 0 (Metric.mem_ball_self (by norm_num)) 0
          (Metric.mem_ball_self hρ) (by simp)
      show 1 + T (0, (t x * (1 / 4) - 1) * (1 / 2)) = 1
      rw [hw0, ← h00, add_zero]

private theorem an29_globalDensity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {S : Set E} (hS : IsOpen S) (ht : AnalyticOnNhd ℂ t S)
    (hb : ∀ x ∈ S, ‖t x / 4 - 1‖ < 1 / 2) :
    ∃ σ : E → ℂ, AnalyticOnNhd ℂ σ S ∧ (∀ x, σ x ≠ 0) ∧
      (∀ x ∈ S, 4 * σ x ^ 2 = t x ∧ (t x = 4 → σ x = 1)) ∧ ∀ x, x ∉ S → σ x = 1 := by
  obtain ⟨σ₀, ha, hσ⟩ := an27_sqrtBranch ht hb
  classical
  refine ⟨fun x => if x ∈ S then σ₀ x else 1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine (ha x hx).congr ?_
    filter_upwards [hS.mem_nhds hx] with y hy
    simp [hy]
  · intro x
    by_cases hx : x ∈ S
    · show (if x ∈ S then σ₀ x else 1) ≠ 0
      simpa [hx] using (hσ x hx).2.1
    · show (if x ∈ S then σ₀ x else 1) ≠ 0
      simp [hx]
  · intro x hx
    have e : (if x ∈ S then σ₀ x else 1) = σ₀ x := by simp [hx]
    show 4 * (if x ∈ S then σ₀ x else 1) ^ 2 = t x ∧
      (t x = 4 → (if x ∈ S then σ₀ x else 1) = 1)
    rw [e]
    exact ⟨(hσ x hx).1, (hσ x hx).2.2⟩
  · intro x hx
    show (if x ∈ S then σ₀ x else 1) = 1
    simp [hx]

private def an31AuxTrace {Q : Type} (I : Q × MPt → MPt) (gf : Q → MetricField)
    (w : Q × MPt) : ℂ :=
  ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
    ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2)⁻¹) i j

private theorem an31_prescribedAux_of_pullback {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {g : MetricField}
    (hdet : ∀ x ∈ ball (0 : MPt) D.pointRadius,
      (ActualNonlinearMetricPullback.pullback (storedEval Y true) g x).det ≠ 0)
    (hσ : ∀ x ∈ ball (0 : MPt) D.pointRadius, Y (.density false) x ≠ 0)
    (htr : ∀ x ∈ ball (0 : MPt) D.pointRadius,
      4 * Y (.density false) x ^ 2 = ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
        ((ActualNonlinearMetricPullback.pullback (storedEval Y true) g x)⁻¹) i j)
    (hnull : ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ r s : ℂ,
      r ∈ ({-1, 0, 1} : Set ℂ) → s ∈ ({-1, 0, 1} : Set ℂ) →
      dotProduct
        (fun j => fderiv ℂ (fun y => Y (.graph (false, false)) (y, ![r, s])) x (Pi.single j 1))
        (((ActualNonlinearMetricPullback.pullback (storedEval Y true) g x)⁻¹).mulVec
          (fun j => fderiv ℂ (fun y => Y (.graph (false, false)) (y, ![r, s])) x
            (Pi.single j 1))) = 0) :
    IsPrescribedAuxiliaryMetric D Y g := by
  unfold IsPrescribedAuxiliaryMetric IsNineDirectionMetric
  intro x hx
  obtain ⟨h1, h2, h3⟩ := an27_auxMetric_trace (hdet x hx) (hσ x hx) (htr x hx)
  refine ⟨h1, h2, fun r s hr hs => ?_⟩
  show dotProduct
      (fun j => fderiv ℂ (fun y => Y (.graph (false, false)) (y, ![r, s])) x (Pi.single j 1))
      (((Y (.density false) x ^ 2 •
        ActualNonlinearMetricPullback.pullback (storedEval Y true) g x)⁻¹).mulVec
        (fun j => fderiv ℂ (fun y => Y (.graph (false, false)) (y, ![r, s])) x
          (Pi.single j 1))) = 0
  rw [h3, hnull x hx r s hr hs, mul_zero]

end AuxDensity

section AuxKodaira

open Metric Filter Matrix FixedTangent PlaneWaves CoordinateFields
open scoped Topology

private theorem an40_fderiv_pi_apply {Φ : MPt → P9Pt} {x : MPt} (h : DifferentiableAt ℂ Φ x)
    (i : Fin 5) (v : MPt) : fderiv ℂ Φ x v i = fderiv ℂ (fun y => Φ y i) x v := by
  have h2 : HasFDerivAt (fun y => Φ y i)
      ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).comp (fderiv ℂ Φ x)) x :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).hasFDerivAt.comp x h.hasFDerivAt
  rw [h2.fderiv]
  rfl

private theorem an40_jet_diff (f : MPt → K5Dir → ℂ) (x : MPt) (q : K5Dir)
    (h0 : DifferentiableAt ℂ (fun y => f y q) x)
    (h1 : DifferentiableAt ℂ (fun y => fderiv ℂ (f y) q (Pi.single 0 1)) x)
    (h2 : DifferentiableAt ℂ (fun y => fderiv ℂ (f y) q (Pi.single 1 1)) x) :
    DifferentiableAt ℂ (fun y => k5Jet1 (f y) q) x := by
  have hc0 : (fun y => k5Jet1 (f y) q 0) =
      fun y => f y q - q 0 * fderiv ℂ (f y) q (Pi.single 0 1) := by
    funext y
    simp [k5Jet1]
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · show DifferentiableAt ℂ (fun y => k5Jet1 (f y) q 0) x
    rw [hc0]
    exact h0.sub (h1.const_mul (q 0))
  · simpa [k5Jet1] using h1
  · simp [k5Jet1]
  · simpa [k5Jet1] using h2.neg
  · simp [k5Jet1]

private theorem an40_jet_alpha (f : MPt → K5Dir → ℂ) (x : MPt) (q : K5Dir)
    (h0 : DifferentiableAt ℂ (fun y => f y q) x)
    (h1 : DifferentiableAt ℂ (fun y => fderiv ℂ (f y) q (Pi.single 0 1)) x)
    (h2 : DifferentiableAt ℂ (fun y => fderiv ℂ (f y) q (Pi.single 1 1)) x) (v : MPt) :
    k5AlphaCLM (k5Jet1 (f x) q) (fderiv ℂ (fun y => k5Jet1 (f y) q) x v) =
      fderiv ℂ (fun y => f y q) x v := by
  have hJ := an40_jet_diff f x q h0 h1 h2
  have e0 : fderiv ℂ (fun y => k5Jet1 (f y) q) x v 0 = fderiv ℂ (fun y => f y q) x v -
      q 0 * fderiv ℂ (fun y => fderiv ℂ (f y) q (Pi.single 0 1)) x v := by
    rw [an40_fderiv_pi_apply hJ]
    have hc : (fun y => k5Jet1 (f y) q 0) =
        fun y => f y q - q 0 * fderiv ℂ (f y) q (Pi.single 0 1) := by
      funext y
      simp [k5Jet1]
    have hd : HasFDerivAt (fun y => f y q - q 0 * fderiv ℂ (f y) q (Pi.single 0 1))
        (fderiv ℂ (fun y => f y q) x -
          q 0 • fderiv ℂ (fun y => fderiv ℂ (f y) q (Pi.single 0 1)) x) x :=
      h0.hasFDerivAt.sub (h1.hasFDerivAt.const_mul (q 0))
    rw [hc, hd.fderiv]
    simp
  have e1 : fderiv ℂ (fun y => k5Jet1 (f y) q) x v 1 =
      fderiv ℂ (fun y => fderiv ℂ (f y) q (Pi.single 0 1)) x v := by
    rw [an40_fderiv_pi_apply hJ]
    have hc : (fun y => k5Jet1 (f y) q 1) = fun y => fderiv ℂ (f y) q (Pi.single 0 1) := by
      funext y
      simp [k5Jet1]
    rw [hc]
  have e4 : fderiv ℂ (fun y => k5Jet1 (f y) q) x v 4 = 0 := by
    rw [an40_fderiv_pi_apply hJ]
    have hc : (fun y => k5Jet1 (f y) q 4) = fun _ => q 1 := by
      funext y
      simp [k5Jet1]
    rw [hc]
    simp
  have hz2 : k5Jet1 (f x) q 2 = q 0 := by simp [k5Jet1]
  have hα : ∀ z u : P9Pt, k5AlphaCLM z u = u 0 + z 2 * u 1 + z 3 * u 4 := fun z u => by
    simp [k5AlphaCLM]
  rw [hα, e0, e1, e4, hz2]
  ring

private theorem an40_moser_pull (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (M M' : P9Pt → P9Pt)
    (Ψ : MPt → P9Pt) (x : MPt) {sgn μ : ℂ} (hμ : μ ≠ 0) (hs : sgn * sgn = 1)
    (hright : ∀ᶠ y in 𝓝 x, M (M' (Ψ y)) = Ψ y)
    (hM : DifferentiableAt ℂ M (M' (Ψ x)))
    (hN : DifferentiableAt ℂ (fun y => M' (Ψ y)) x)
    (hid : ∀ v, sgn * α (M (M' (Ψ x))) (fderiv ℂ M (M' (Ψ x)) v) =
      μ * k5AlphaCLM (M' (Ψ x)) v) (v : MPt) :
    k5AlphaCLM (M' (Ψ x)) (fderiv ℂ (fun y => M' (Ψ y)) x v) =
      sgn / μ * α (Ψ x) (fderiv ℂ Ψ x v) := by
  have hc : HasFDerivAt (fun y => M (M' (Ψ y)))
      ((fderiv ℂ M (M' (Ψ x))).comp (fderiv ℂ (fun y => M' (Ψ y)) x)) x :=
    HasFDerivAt.comp (g := M) (f := fun y => M' (Ψ y)) x hM.hasFDerivAt hN.hasFDerivAt
  have hΨ : HasFDerivAt Ψ
      ((fderiv ℂ M (M' (Ψ x))).comp (fderiv ℂ (fun y => M' (Ψ y)) x)) x :=
    hc.congr_of_eventuallyEq (hright.mono fun y hy => hy.symm)
  have hx : M (M' (Ψ x)) = Ψ x := hright.self_of_nhds
  rw [hΨ.fderiv, ContinuousLinearMap.comp_apply]
  have h := hid (fderiv ℂ (fun y => M' (Ψ y)) x v)
  rw [hx] at h
  have h2 : α (Ψ x) (fderiv ℂ M (M' (Ψ x)) (fderiv ℂ (fun y => M' (Ψ y)) x v)) =
      sgn * (μ * k5AlphaCLM (M' (Ψ x)) (fderiv ℂ (fun y => M' (Ψ y)) x v)) := by
    rw [← h, ← mul_assoc, hs, one_mul]
  rw [h2, div_mul_eq_mul_div, eq_div_iff hμ]
  linear_combination -(μ * k5AlphaCLM (M' (Ψ x)) (fderiv ℂ (fun y => M' (Ψ y)) x v)) * hs

private theorem an40_phys_graph_kodaira
    (hScreen : T_5_3_sky_screen_evaluation) (hKod : T_4_2_sky_kodaira)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hflow : IsHitFlowData g F γ ρ R K T) (hr : 0 < r) (hrR : r ≤ R) (hTm : 3 * r ≤ Tm)
    (hTmT : Tm ≤ T) (htrans : IsHitTransition F γ Tm r e φ)
    (I : MPt → MPt) (w : MPt → ℂ × ℂ) (x : MPt) (hx : ‖I x‖ < r / 5) (a b : Bool) (i : ι)
    (hin : AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e (I x) a b (w x)) i)
    (hI : DifferentiableAt ℂ I x) (hw : DifferentiableAt ℂ w x) (v : MPt) :
    hilbertForm g F e i (atlasCoord φ (skyFamily F γ Tm r e (I x) a b (w x)) i)
        (fderiv ℂ (fun y => atlasCoord φ (skyFamily F γ Tm r e (I y) a b (w y)) i) x v) =
      skyTwist F γ Tm r e φ (I x) a b (w x) i *
        metricPair (g (I x)) ((F (I x)).mulVec (nullDir (a, b) (w x))) (fderiv ℂ I x v) := by
  unfold T_5_3_sky_screen_evaluation at hScreen
  unfold T_4_2_sky_kodaira at hKod
  have h := hScreen g F γ ρ R K T r Tm ι e φ hflow hr hrR hTm hTmT
    htrans (I x) hx a b (w x) i hin
  let q2 : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y =>
    atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) i
  have hs : Function.Surjective (fderiv ℂ q2 (I x, w x)) := h.1
  have hd2 : DifferentiableAt ℂ q2 (I x, w x) := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hs
    obtain ⟨u, hu⟩ := hs (Pi.single 0 1)
    have h0 := congrFun hu 0
    simp at h0
  have hpair : HasFDerivAt (fun y => (I y, w y)) ((fderiv ℂ I x).prod (fderiv ℂ w x)) x :=
    hI.hasFDerivAt.prodMk hw.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => q2 (I y, w y))
      ((fderiv ℂ q2 (I x, w x)).comp ((fderiv ℂ I x).prod (fderiv ℂ w x))) x :=
    HasFDerivAt.comp (g := q2) x hd2.hasFDerivAt hpair
  have hval : fderiv ℂ (fun y => q2 (I y, w y)) x v =
      fderiv ℂ q2 (I x, w x) (fderiv ℂ I x v, 0) +
        fderiv ℂ q2 (I x, w x) (0, fderiv ℂ w x v) := by
    have hsplit : ((fderiv ℂ I x v, fderiv ℂ w x v) : MPt × (ℂ × ℂ)) =
        (fderiv ℂ I x v, 0) + (0, fderiv ℂ w x v) := by simp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hsplit,
      map_add]
  have hpx : HasFDerivAt (fun y : MPt => q2 (y, w x))
      ((fderiv ℂ q2 (I x, w x)).comp
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] ℂ × ℂ))) (I x) :=
    HasFDerivAt.comp (g := q2) (I x) hd2.hasFDerivAt
      ((hasFDerivAt_id (I x)).prodMk (hasFDerivAt_const (w x) (I x)))
  have hfx : fderiv ℂ (fun x' => atlasCoord φ (skyFamily F γ Tm r e x' a b (w x)) i) (I x)
      (fderiv ℂ I x v) = fderiv ℂ q2 (I x, w x) (fderiv ℂ I x v, 0) := by
    change fderiv ℂ (fun y : MPt => q2 (y, w x)) (I x) (fderiv ℂ I x v) = _
    rw [hpx.fderiv]
    simp
  have hleg : hilbertForm g F e i (q2 (I x, w x))
      (fderiv ℂ q2 (I x, w x) (0, fderiv ℂ w x v)) = 0 :=
    ((h.2 (0 : MPt) (fderiv ℂ w x v)).1).2 (by simp [metricPair])
  have hkod := hKod g F γ ρ R K T r Tm ι e φ hflow hr hrR hTm hTmT htrans
    (I x) hx (fderiv ℂ I x v) a b (w x) i hin
  change hilbertForm g F e i (q2 (I x, w x)) (fderiv ℂ (fun y => q2 (I y, w y)) x v) = _
  rw [hval, map_add, hleg, add_zero, ← hfx]
  exact hkod

private theorem an40_frame_null (hNull : T_4_2_null_readout)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {y : Point}
    (hF : (F y)ᵀ * g y * F y = metric) (c : Bool × Bool) (z : ℂ × ℂ) :
    dotProduct ((F y).mulVec (nullDir c z)) ((g y).mulVec ((F y).mulVec (nullDir c z))) = 0 := by
  unfold T_4_2_null_readout at hNull
  obtain ⟨h0, -⟩ := hNull
  have h1 := h0 c z
  unfold metricPair at h1
  rw [← hF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose] at h1
  exact h1

private theorem an40_grad_of_pair (f : MPt → ℂ) (I : MPt → MPt) (G : Matrix Index Index ℂ)
    (x : MPt) (c : ℂ) (k : Index → ℂ) (hsym : Gᵀ = G)
    (h : ∀ v, fderiv ℂ f x v = c * dotProduct k (G.mulVec (fderiv ℂ I x v))) :
    (fun j => fderiv ℂ f x (Pi.single j 1)) =
      c • ((ActualNonlinearMetricPullback.jacobian I x)ᵀ * G).mulVec k := by
  funext j
  rw [h, Pi.smul_apply, smul_eq_mul]
  congr 1
  calc dotProduct k (G.mulVec (fderiv ℂ I x (Pi.single j 1)))
      = dotProduct (Matrix.vecMul k G) (fderiv ℂ I x (Pi.single j 1)) :=
        Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (G.mulVec k) (fderiv ℂ I x (Pi.single j 1)) := by
        rw [← Matrix.mulVec_transpose, hsym]
    _ = dotProduct (fderiv ℂ I x (Pi.single j 1)) (G.mulVec k) := dotProduct_comm _ _
    _ = ((ActualNonlinearMetricPullback.jacobian I x)ᵀ * G).mulVec k j := by
        rw [← Matrix.mulVec_mulVec]
        rfl

private theorem an40_partial_diff (F : MPt × K5Dir → ℂ) (x : MPt) (q u : K5Dir)
    (hF : AnalyticAt ℂ F (x, q)) :
    DifferentiableAt ℂ (fun y => fderiv ℂ (fun q' => F (y, q')) q u) x := by
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℂ (fun q' => F (y, q')) q u = fderiv ℂ F (y, q) (0, u) := by
    have h1 : ∀ᶠ p in 𝓝 (x, q), AnalyticAt ℂ F p := hF.eventually_analyticAt
    have h2 : Tendsto (fun y : MPt => (y, q)) (𝓝 x) (𝓝 (x, q)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    filter_upwards [h2.eventually h1] with y hy
    have hc : HasFDerivAt (fun q' => F (y, q'))
        ((fderiv ℂ F (y, q)).comp
          ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir))) q :=
      HasFDerivAt.comp (g := F) q hy.differentiableAt.hasFDerivAt
        ((hasFDerivAt_const y q).prodMk (hasFDerivAt_id q))
    rw [hc.fderiv]
    simp
  have hA : AnalyticAt ℂ (fderiv ℂ F) (x, q) := hF.fderiv
  have hcomp : DifferentiableAt ℂ (fun y : MPt => fderiv ℂ F (y, q)) x :=
    hA.differentiableAt.comp x (differentiableAt_id.prodMk (differentiableAt_const q))
  have hd : DifferentiableAt ℂ (fun y => fderiv ℂ F (y, q) (0, u)) x :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), u)).differentiableAt.comp x hcomp
  exact hd.congr_of_eventuallyEq hev

private theorem an40_graphKodaira_point
    (hScreen : T_5_3_sky_screen_evaluation) (hKod : T_4_2_sky_kodaira)
    (hNull : T_4_2_null_readout)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hflow : IsHitFlowData g F γ ρ R K T) (hr : 0 < r) (hrR : r ≤ R) (hTm : 3 * r ≤ Tm)
    (hTmT : Tm ≤ T) (htrans : IsHitTransition F γ Tm r e φ)
    (I : MPt → MPt) (w : MPt → ℂ × ℂ) (x : MPt) (hx : ‖I x‖ < r / 5) (a b : Bool) (i : ι)
    (hin : AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e (I x) a b (w x)) i)
    (hI : DifferentiableAt ℂ I x) (hw : DifferentiableAt ℂ w x)
    (f : MPt → K5Dir → ℂ) (q : K5Dir)
    (h0 : DifferentiableAt ℂ (fun y => f y q) x)
    (h1 : DifferentiableAt ℂ (fun y => fderiv ℂ (f y) q (Pi.single 0 1)) x)
    (h2 : DifferentiableAt ℂ (fun y => fderiv ℂ (f y) q (Pi.single 1 1)) x)
    (M M' : P9Pt → P9Pt) {sgn μ : ℂ} (hμ : μ ≠ 0) (hs : sgn * sgn = 1)
    (hjet : ∀ᶠ y in 𝓝 x,
      k5Jet1 (f y) q = M' (atlasCoord φ (skyFamily F γ Tm r e (I y) a b (w y)) i))
    (hright : ∀ᶠ y in 𝓝 x,
      M (M' (atlasCoord φ (skyFamily F γ Tm r e (I y) a b (w y)) i)) =
        atlasCoord φ (skyFamily F γ Tm r e (I y) a b (w y)) i)
    (hM : DifferentiableAt ℂ M (M' (atlasCoord φ (skyFamily F γ Tm r e (I x) a b (w x)) i)))
    (hid : ∀ v, sgn * hilbertForm g F e i
        (M (M' (atlasCoord φ (skyFamily F γ Tm r e (I x) a b (w x)) i)))
        (fderiv ℂ M (M' (atlasCoord φ (skyFamily F γ Tm r e (I x) a b (w x)) i)) v) =
      μ * k5AlphaCLM (M' (atlasCoord φ (skyFamily F γ Tm r e (I x) a b (w x)) i)) v) :
    ∃ (c : ℂ) (k : Index → ℂ), dotProduct k ((g (I x)).mulVec k) = 0 ∧
      (fun j => fderiv ℂ (fun y => f y q) x (Pi.single j 1)) =
        c • ((ActualNonlinearMetricPullback.jacobian I x)ᵀ * g (I x)).mulVec k := by
  have hIR : I x ∈ Metric.ball (0 : Point) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hIρ : ‖I x‖ < ρ := by linarith [hflow.2.2.1]
  have hframe : (F (I x))ᵀ * g (I x) * F (I x) = metric :=
    ((hflow.2.2.2.2.2.1).2 (I x) hIR).2.1
  have hsym : (g (I x))ᵀ = g (I x) := by
    ext a' b'
    exact ((hflow.2.2.2.2.1 (I x) hIρ).2.1 b' a')
  have hJ := an40_jet_diff f x q h0 h1 h2
  have hjet' : (fun y => M' (atlasCoord φ (skyFamily F γ Tm r e (I y) a b (w y)) i)) =ᶠ[𝓝 x]
      fun y => k5Jet1 (f y) q := hjet.mono fun y hy => hy.symm
  have hN : DifferentiableAt ℂ
      (fun y => M' (atlasCoord φ (skyFamily F γ Tm r e (I y) a b (w y)) i)) x :=
    hJ.congr_of_eventuallyEq hjet'
  refine ⟨sgn / μ * skyTwist F γ Tm r e φ (I x) a b (w x) i,
    (F (I x)).mulVec (nullDir (a, b) (w x)), an40_frame_null hNull hframe (a, b) (w x), ?_⟩
  refine an40_grad_of_pair (fun y => f y q) I (g (I x)) x _ _ hsym fun v => ?_
  have hA := an40_jet_alpha f x q h0 h1 h2 v
  rw [hjet.self_of_nhds, ← hjet'.fderiv_eq] at hA
  have hP := an40_moser_pull (hilbertForm g F e i) M M'
    (fun y => atlasCoord φ (skyFamily F γ Tm r e (I y) a b (w y)) i) x hμ hs hright hM hN hid v
  have hK := an40_phys_graph_kodaira hScreen hKod g F γ ρ R K T r Tm ι e φ hflow hr hrR hTm hTmT
    htrans I w x hx a b i hin hI hw v
  rw [← hA, hP, hK]
  unfold metricPair
  ring

private theorem an40_label_norm' {r s : ℂ} (hr : r ∈ ({-1, 0, 1} : Set ℂ))
    (hs : s ∈ ({-1, 0, 1} : Set ℂ)) : ‖(![r, s] : K5Dir)‖ ≤ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
  have h1 : ‖r‖ ≤ 1 := by rcases hr with h | h | h <;> simp [h]
  have h2 : ‖s‖ ≤ 1 := by rcases hs with h | h | h <;> simp [h]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  fin_cases j
  · simpa using h1
  · simpa using h2

private theorem an40_sign_sq' (i : K5Chart) :
    generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem an40_hkod_of_launch
    (hScreen : T_5_3_sky_screen_evaluation) (hKod : T_4_2_sky_kodaira)
    (hNull : T_4_2_null_readout)
    {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ r K T : ℝ) (S : RayTuple K5Chart)
    (hflow : IsHitFlowData g F γ ρ r K T)
    (htrans : IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart))
    (hnorm : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A r T) S)
    (hmos : IsPrescribedMoser P (hilbertForm g F P.physicalChart) D Y)
    (hdir : 1 < D.directionRadius)
    (hI : ∀ x ∈ ball (0 : MPt) D.pointRadius, DifferentiableAt ℂ (storedEval Y true) x)
    (hIr : ∀ x ∈ ball (0 : MPt) D.pointRadius, ‖storedEval Y true x‖ < r / 5)
    (hgr : ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graph (false, false)) w) (x, q) ∧
      ∀ s, AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graphDirectionInverse (false, false) s) w)
        (x, q))
    (hMd : ∀ z ∈ D.chart (false, false),
      DifferentiableAt ℂ (storedMoser Y (false, false) false) z)
    (himg : ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      ∃ v ∈ D.chart (false, false), storedMoser Y (false, false) false v =
        atlasCoord (hitTransition F γ T r P.physicalChart)
          (skyFamily F γ T r P.physicalChart (storedEval Y true x)
            (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
            (Y (.graphDirectionInverse (false, false) 0) (x, q),
              Y (.graphDirectionInverse (false, false) 1) (x, q))) (false, false)) :
    ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ r s : ℂ,
      r ∈ ({-1, 0, 1} : Set ℂ) → s ∈ ({-1, 0, 1} : Set ℂ) →
      ∃ (c : ℂ) (k : Index → ℂ), dotProduct k ((g (storedEval Y true x)).mulVec k) = 0 ∧
        (fun j => fderiv ℂ (fun y => Y (.graph (false, false)) (y, ![r, s])) x (Pi.single j 1)) =
          c • ((ActualNonlinearMetricPullback.jacobian (storedEval Y true) x)ᵀ *
            g (storedEval Y true x)).mulVec k := by
  intro x hx r₀ s₀ hr₀ hs₀
  obtain ⟨_U, _O, _φ, _α, _c, _Q, _G, _H, _I', _X', _T'⟩ := S
  obtain ⟨-, -, hpts⟩ := hnorm
  obtain ⟨_flow, _field, hmo⟩ := hmos
  set q : K5Dir := ![r₀, s₀]
  have hq : ‖q‖ < D.directionRadius := lt_of_le_of_lt (an40_label_norm' hr₀ hs₀) hdir
  set i : K5Chart := (false, false)
  set M := storedMoser Y i false
  set M' := storedMoser Y i true
  let w : MPt → ℂ × ℂ := fun y => (Y (.graphDirectionInverse i 0) (y, q),
    Y (.graphDirectionInverse i 1) (y, q))
  let Ψ : MPt → P9Pt := fun y => atlasCoord (hitTransition F γ T r P.physicalChart)
    (skyFamily F γ T r P.physicalChart (storedEval Y true y) (P.physicalChart i).1
      (P.physicalChart i).2 (w y)) i
  have hball : ball (0 : MPt) D.pointRadius ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hclause : ∀ y ∈ ball (0 : MPt) D.pointRadius,
      AtlasInChart (fun i j => hitOverlap F γ T r (P.physicalChart i) (P.physicalChart j))
        (skyFamily F γ T r P.physicalChart (storedEval Y true y) (P.physicalChart i).1
          (P.physicalChart i).2 (w y)) i ∧
      k5Jet1 (fun q' => Y (.graph i) (y, q')) q = M' (Ψ y) := by
    intro y hy
    obtain ⟨-, -, -, -, hgr'⟩ := hpts y hy
    obtain ⟨g1, -, -, -, -, -, g7⟩ := hgr' i q hq
    exact ⟨g1, g7.symm⟩
  have hjet : ∀ᶠ y in 𝓝 x, k5Jet1 (fun q' => Y (.graph i) (y, q')) q = M' (Ψ y) := by
    filter_upwards [hball] with y hy
    exact (hclause y hy).2
  have hright : ∀ᶠ y in 𝓝 x, M (M' (Ψ y)) = Ψ y := by
    filter_upwards [hball] with y hy
    obtain ⟨v, hv, hMv⟩ := himg y hy q hq
    have hleft : M' (M v) = v := (hmo i v hv).2.2.1
    have hΨ : Ψ y = M v := hMv.symm
    rw [hΨ, hleft]
  obtain ⟨v, hv, hMv⟩ := himg x hx q hq
  have hzv' : M' (Ψ x) = v := by
    have hl : M' (M v) = v := (hmo i v hv).2.2.1
    have hΨx : Ψ x = M v := hMv.symm
    rw [hΨx]
    exact hl
  have hμ : Y (.moserMultiplier i false) (M' (Ψ x)) ≠ 0 := by
    rw [hzv']
    exact left_ne_zero_of_mul_eq_one (hmo i v hv).2.2.2.2.1
  have hM : DifferentiableAt ℂ M (M' (Ψ x)) := by
    rw [hzv']
    exact hMd v hv
  have hid : ∀ u, generationHilbertFrameSign i * hilbertForm g F P.physicalChart i
      (M (M' (Ψ x))) (fderiv ℂ M (M' (Ψ x)) u) =
      Y (.moserMultiplier i false) (M' (Ψ x)) * k5AlphaCLM (M' (Ψ x)) u := by
    rw [hzv']
    exact (hmo i v hv).2.2.2.1
  have hIx := hIr x hx
  have hgx := hgr x hx q hq
  have hpair : DifferentiableAt ℂ (fun y : MPt => ((y, q) : MPt × K5Dir)) x :=
    differentiableAt_id.prodMk (differentiableAt_const q)
  have h0 : DifferentiableAt ℂ (fun y => Y (.graph i) (y, q)) x :=
    hgx.1.differentiableAt.comp x hpair
  have hw : DifferentiableAt ℂ w x :=
    ((hgx.2 0).differentiableAt.comp x hpair).prodMk ((hgx.2 1).differentiableAt.comp x hpair)
  have h1 := an40_partial_diff (fun w' : MPt × K5Dir => Y (.graph i) w') x q (Pi.single 0 1)
    hgx.1
  have h2 := an40_partial_diff (fun w' : MPt × K5Dir => Y (.graph i) w') x q (Pi.single 1 1)
    hgx.1
  exact an40_graphKodaira_point hScreen hKod hNull g F γ ρ r K T r T K5Chart P.physicalChart
    (hitTransition F γ T r P.physicalChart) hflow hflow.1 le_rfl hflow.2.1 le_rfl htrans
    (storedEval Y true) w x hIx (P.physicalChart i).1 (P.physicalChart i).2 i
    (hclause x hx).1 (hI x hx) hw (fun y q' => Y (.graph i) (y, q')) q h0 h1 h2 M M' hμ
    (an40_sign_sq' i) hjet hright hM hid

private theorem an40_null_of_dual' {B : Matrix Index Index ℂ} (hB : B.det ≠ 0) (u : Index → ℂ)
    (c : ℂ) (hu : dotProduct u (B.mulVec u) = 0) :
    dotProduct (c • B.mulVec u) (B⁻¹.mulVec (c • B.mulVec u)) = 0 := by
  rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul (A := B) (isUnit_iff_ne_zero.mpr hB),
    one_mulVec, smul_dotProduct, dotProduct_smul, dotProduct_comm, hu, smul_zero, smul_zero]

private theorem an40_null_pullback' {J G : Matrix Index Index ℂ} (hdet : (Jᵀ * G * J).det ≠ 0)
    (k : Index → ℂ) (hk : dotProduct k (G.mulVec k) = 0) (c : ℂ) (ℓ : Index → ℂ)
    (hℓ : ℓ = c • (Jᵀ * G).mulVec k) :
    dotProduct ℓ ((Jᵀ * G * J)⁻¹.mulVec ℓ) = 0 := by
  have hJ : J.det ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
    ring
  have hJu : J.mulVec (J⁻¹.mulVec k) = k := by
    rw [mulVec_mulVec, mul_nonsing_inv (A := J) (isUnit_iff_ne_zero.mpr hJ), one_mulVec]
  have hBu : (Jᵀ * G * J).mulVec (J⁻¹.mulVec k) = (Jᵀ * G).mulVec k := by
    rw [← mulVec_mulVec, hJu]
  have hnull : dotProduct (J⁻¹.mulVec k) ((Jᵀ * G * J).mulVec (J⁻¹.mulVec k)) = 0 := by
    rw [hBu, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hJu]
    exact hk
  rw [hℓ, ← hBu]
  exact an40_null_of_dual' hdet _ c hnull

private theorem an40_nineNull_of_launch
    (hScreen : T_5_3_sky_screen_evaluation) (hKod : T_4_2_sky_kodaira)
    (hNull : T_4_2_null_readout)
    {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ r K T : ℝ) (S : RayTuple K5Chart)
    (hflow : IsHitFlowData g F γ ρ r K T)
    (htrans : IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart))
    (hnorm : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A r T) S)
    (hmos : IsPrescribedMoser P (hilbertForm g F P.physicalChart) D Y)
    (hdir : 1 < D.directionRadius)
    (hI : ∀ x ∈ ball (0 : MPt) D.pointRadius, DifferentiableAt ℂ (storedEval Y true) x)
    (hIr : ∀ x ∈ ball (0 : MPt) D.pointRadius, ‖storedEval Y true x‖ < r / 5)
    (hgr : ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graph (false, false)) w) (x, q) ∧
      ∀ s, AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graphDirectionInverse (false, false) s) w)
        (x, q))
    (hMd : ∀ z ∈ D.chart (false, false),
      DifferentiableAt ℂ (storedMoser Y (false, false) false) z)
    (himg : ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      ∃ v ∈ D.chart (false, false), storedMoser Y (false, false) false v =
        atlasCoord (hitTransition F γ T r P.physicalChart)
          (skyFamily F γ T r P.physicalChart (storedEval Y true x)
            (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
            (Y (.graphDirectionInverse (false, false) 0) (x, q),
              Y (.graphDirectionInverse (false, false) 1) (x, q))) (false, false))
    (hdet : ∀ x ∈ ball (0 : MPt) D.pointRadius,
      (ActualNonlinearMetricPullback.pullback (storedEval Y true) g x).det ≠ 0) :
    ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ s₁ s₂ : ℂ,
      s₁ ∈ ({-1, 0, 1} : Set ℂ) → s₂ ∈ ({-1, 0, 1} : Set ℂ) →
      dotProduct
        (fun j => fderiv ℂ (fun y => Y (.graph (false, false)) (y, ![s₁, s₂])) x (Pi.single j 1))
        (((ActualNonlinearMetricPullback.pullback (storedEval Y true) g x)⁻¹).mulVec
          (fun j => fderiv ℂ (fun y => Y (.graph (false, false)) (y, ![s₁, s₂])) x
            (Pi.single j 1))) = 0 := by
  intro x hx s₁ s₂ h₁ h₂
  obtain ⟨c, k, hk, hℓ⟩ := an40_hkod_of_launch hScreen hKod hNull Λ g F γ A ρ r K T S hflow
    htrans hnorm hmos hdir hI hIr hgr hMd himg x hx s₁ s₂ h₁ h₂
  exact an40_null_pullback' (hdet x hx) k hk c _ hℓ

end AuxKodaira

open Metric FixedTangent PlaneWaves CoordinateFields

/-- Proof of `T_6_2_an49_aux_kernel` from `T_5_3_sky_screen_evaluation`, `T_4_2_sky_kodaira`,
and `T_4_2_null_readout`. -/
theorem S_6_2_an49_aux_kernel_v1
    (hScreen : T_5_3_sky_screen_evaluation)
    (hKod : T_4_2_sky_kodaira)
    (hNull : T_4_2_null_readout) :
    T_6_2_an49_aux_kernel := by
  unfold T_6_2_an49_aux_kernel
  intro k P W I S hS hSan hSb hSdet hSmark
  obtain ⟨dens, hda, hdne, hdS, hdout⟩ :=
    an29_globalDensity (t := an31AuxTrace I (fun q : GenerationParam k × ℂ => W.metric q.1 q.2))
      hS hSan hSb
  have hd0 : ∀ q, dens (q, 0) = 1 := by
    intro q
    by_cases hq : ((q, 0) : (GenerationParam k × ℂ) × MPt) ∈ S
    · exact (hdS _ hq).2 (hSmark _ hq rfl)
    · exact hdout _ hq
  refine ⟨dens, hda, fun q x => hdne (q, x), hd0, fun w hw => (hdS w hw).1, ?_⟩
  intro p ε D Y Λ Sray hflow htrans hnorm hmos hdir hsub hEv hYdens hIa hIr hgr hMd himg
  have hEq : storedEval Y true = fun x => I ((p, ε), x) := funext hEv
  have hdetY : ∀ x ∈ ball (0 : MPt) D.pointRadius,
      (ActualNonlinearMetricPullback.pullback (storedEval Y true) (W.metric p ε) x).det ≠ 0 := by
    intro x hx
    rw [hEq]
    exact hSdet ((p, ε), x) (hsub x hx)
  refine an31_prescribedAux_of_pullback hdetY (fun x _ => by rw [hYdens x]; exact hdne _)
    (fun x hx => by rw [hYdens x, hEq]; exact (hdS ((p, ε), x) (hsub x hx)).1) ?_
  exact an40_nineNull_of_launch hScreen hKod hNull Λ (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
    (W.parallelTractor p ε) W.radius W.chartRadius W.velocityBound W.timeRadius Sray
    hflow htrans hnorm hmos hdir (by rw [hEq]; exact hIa) (by rw [hEq]; exact hIr)
    hgr hMd himg hdetY

end ProjectiveTwistorEinsteinGerms.Cards
