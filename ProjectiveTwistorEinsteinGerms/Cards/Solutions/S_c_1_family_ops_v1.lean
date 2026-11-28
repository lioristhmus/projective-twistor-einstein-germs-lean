module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_family_ops
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_family_ops_v1.memi (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) (i : Fin 4)
    (w : ℂ) (hw : ‖w‖ ≤ ‖x i‖) : Function.update x i w ∈ c1Polydisc ρ := by
  have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx'
  show Function.update x i w ∈ Metric.ball 0 ρ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hw.trans_lt ((norm_le_pi_norm x j).trans_lt hx')
  · rw [Function.update_of_ne hj]
    exact (norm_le_pi_norm x j).trans_lt hx'

theorem S_c_1_family_ops_v1.norm_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (w : ℂ) :
    ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg w) hs.2

theorem S_c_1_family_ops_v1.upd_diff (σ : ℂ) :
    Differentiable ℂ (fun y : C1Pt => Function.update y 1 (σ * y 1)) := by
  have hrep : (fun y : C1Pt => Function.update y 1 (σ * y 1)) =
      fun y => y + (σ * y 1 - y 1) • (Pi.single 1 1 : C1Pt) := by
    funext y i
    by_cases hi : i = 1
    · subst hi
      simp
    · simp [hi]
  rw [hrep]
  have hap : Differentiable ℂ (fun y : C1Pt => y 1) := differentiable_apply 1
  exact differentiable_id.add (((hap.const_mul σ).sub hap).smul_const _)

theorem S_c_1_family_ops_v1.at_diff : Differentiable ℂ (c1AtTime 0) := by
  have hrep : c1AtTime 0 = fun x : C1Pt => x + (0 - x 0) • (Pi.single 0 1 : C1Pt) := by
    funext x i
    by_cases hi : i = 0
    · subst hi
      simp [c1AtTime]
    · simp [c1AtTime, hi]
  rw [hrep]
  exact differentiable_id.add
    (((differentiable_const _).sub (differentiable_apply 0)).smul_const _)

theorem S_c_1_family_ops_v1.D_eq {k : ℕ} (F : (Fin k → ℂ) × C1Pt → ℂ) (q : (Fin k → ℂ) × C1Pt)
    (hF : DifferentiableAt ℂ F q) (a : Fin 4) :
    c1D a (fun y => F (q.1, y)) q.2 = fderiv ℂ F q (0, Pi.single a 1) := by
  have hF' : HasFDerivAt F (fderiv ℂ F q) (q.1, id q.2) := hF.hasFDerivAt
  have h := hF'.comp q.2 ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
  unfold c1D
  rw [show (fun y => F (q.1, y)) = F ∘ Prod.mk q.1 from rfl, h.fderiv]
  rfl

theorem S_c_1_family_ops_v1 (h₁ : T_holo_partial_differentiable)
    (h₂ : T_holo_interval_integral_fderiv) : T_c_1_family_ops := by
  have hpd := h₁
  unfold T_holo_partial_differentiable at hpd
  have hII := h₂
  unfold T_holo_interval_integral_fderiv at hII
  unfold T_c_1_family_ops
  intro k U ρ g hU hg
  have hW : IsOpen (U ×ˢ c1Polydisc ρ) := hU.prod Metric.isOpen_ball
  refine ⟨fun a => ?_, ?_, ?_⟩
  · refine (hpd _ _ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (0, Pi.single a 1) hW hg).congr
      fun q hq => ?_
    exact S_c_1_family_ops_v1.D_eq (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) q
      (hg.differentiableAt (hW.mem_nhds hq)) a
  · have hmem : ∀ q ∈ U ×ˢ c1Polydisc ρ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (q.1, Function.update q.2 1 ((s : ℂ) * q.2 1)) ∈ U ×ˢ c1Polydisc ρ := fun q hq s hs =>
      ⟨hq.1, S_c_1_family_ops_v1.memi ρ q.2 hq.2 1 _ (S_c_1_family_ops_v1.norm_le s hs _)⟩
    have hpath : Continuous (fun p : ((Fin k → ℂ) × C1Pt) × ℝ =>
        (p.1.1, Function.update p.1.2 1 ((p.2 : ℂ) * p.1.2 1))) :=
      (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).update 1
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          ((continuous_apply 1).comp (continuous_snd.comp continuous_fst))))
    have hcont : ContinuousOn (fun p : ((Fin k → ℂ) × C1Pt) × ℝ =>
        p.1.2 1 * g p.1.1 (Function.update p.1.2 1 ((p.2 : ℂ) * p.1.2 1)))
        ((U ×ˢ c1Polydisc ρ) ×ˢ Set.Icc 0 1) :=
      ((continuous_apply 1).comp (continuous_snd.comp continuous_fst)).continuousOn.mul
        (hg.continuousOn.comp hpath.continuousOn fun p hp => hmem p.1 hp.1 p.2 hp.2)
    have hdx : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ
        (fun q : (Fin k → ℂ) × C1Pt => q.2 1 * g q.1 (Function.update q.2 1 ((s : ℂ) * q.2 1)))
        (U ×ˢ c1Polydisc ρ) := by
      intro s hs
      have hmap : Differentiable ℂ (fun q : (Fin k → ℂ) × C1Pt =>
          (q.1, Function.update q.2 1 ((s : ℂ) * q.2 1))) :=
        differentiable_fst.prodMk ((S_c_1_family_ops_v1.upd_diff (s : ℂ)).comp differentiable_snd)
      have hc1 : Differentiable ℂ (fun q : (Fin k → ℂ) × C1Pt => q.2 1) := by
        have h := (differentiable_apply 1 : Differentiable ℂ (fun y : C1Pt => y 1)).comp
          (differentiable_snd : Differentiable ℂ (Prod.snd : (Fin k → ℂ) × C1Pt → C1Pt))
        exact h
      exact hc1.differentiableOn.mul (hg.comp hmap.differentiableOn fun q hq => hmem q hq s hs)
    exact (hII _ _ (fun (q : (Fin k → ℂ) × C1Pt) (s : ℝ) =>
      q.2 1 * g q.1 (Function.update q.2 1 ((s : ℂ) * q.2 1))) 0 1 hW
      zero_le_one hcont hdx).1
  · have hmap : Differentiable ℂ (fun q : (Fin k → ℂ) × C1Pt => (q.1, c1AtTime 0 q.2)) :=
      differentiable_fst.prodMk (S_c_1_family_ops_v1.at_diff.comp differentiable_snd)
    exact hg.comp hmap.differentiableOn fun q hq =>
      ⟨hq.1, S_c_1_family_ops_v1.memi ρ q.2 hq.2 0 0 (by simp)⟩

end ProjectiveTwistorEinsteinGerms.Cards
