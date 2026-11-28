module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_dataB_tangential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_dataB_tangential_v1.mem (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) (w : ℂ)
    (hw : ‖w‖ ≤ ‖x 1‖) : Function.update x 1 w ∈ c1Polydisc ρ := by
  have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx'
  show Function.update x 1 w ∈ Metric.ball 0 ρ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
  intro i
  by_cases hi : i = 1
  · subst hi
    rw [Function.update_self]
    exact hw.trans_lt ((norm_le_pi_norm x 1).trans_lt hx')
  · rw [Function.update_of_ne hi]
    exact (norm_le_pi_norm x i).trans_lt hx'

theorem S_c_1_dataB_tangential_v1.slice (R M : ℝ) (T : C1Field) (hR : 0 < R)
    (hT : DifferentiableOn ℂ T (c1Polydisc R)) (hTM : ∀ x ∈ c1Polydisc R, ‖T x‖ ≤ M)
    (k : Fin 4) :
    DifferentiableOn ℂ (c1Slice (c1Comp T 0 k)) (c1Polydisc R) ∧
      ∀ x ∈ c1Polydisc R, ‖c1Slice (c1Comp T 0 k) x‖ ≤ M := by
  have hU : IsOpen (c1Polydisc R) := Metric.isOpen_ball
  have hupd : ∀ x ∈ c1Polydisc R, Function.update x 0 (0 : ℂ) ∈ c1Polydisc R := by
    intro x hx
    have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
    show Function.update x 0 (0 : ℂ) ∈ Metric.ball 0 R
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [Function.update_self, norm_zero]
      exact hR
    · rw [Function.update_of_ne hi]
      exact (norm_le_pi_norm x i).trans_lt hx'
  have hrep : (fun x : C1Pt => Function.update x 0 (0 : ℂ)) =
      fun x => x + (0 - x 0) • (Pi.single 0 1 : C1Pt) := by
    funext x i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  have hP : Differentiable ℂ (fun x : C1Pt => Function.update x 0 (0 : ℂ)) := by
    have hap : Differentiable ℂ (fun y : C1Pt => y 0) := differentiable_apply 0
    rw [hrep]
    exact differentiable_id.fun_add (((differentiable_const (0 : ℂ)).fun_sub hap).smul_const _)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hTx : DifferentiableAt ℂ T (Function.update x 0 0) :=
      hT.differentiableAt (hU.mem_nhds (hupd x hx))
    have h0k : DifferentiableAt ℂ (fun y => T y 0 k) (Function.update x 0 0) :=
      differentiableAt_pi.1 (differentiableAt_pi.1 hTx 0) k
    exact (h0k.comp x (hP x)).differentiableWithinAt
  · show ‖T (Function.update x 0 0) 0 k‖ ≤ M
    exact (norm_le_pi_norm (T (Function.update x 0 0) 0) k).trans
      ((norm_le_pi_norm (T (Function.update x 0 0)) 0).trans (hTM _ (hupd x hx)))

theorem S_c_1_dataB_tangential_v1.Dmul (a : Fin 4) (d : ℂ) (h : C1Pt → ℂ) (x : C1Pt)
    (hh : DifferentiableAt ℂ h x) : c1D a (fun y => d * h y) x = d * c1D a h x := by
  simp only [c1D]
  rw [fderiv_const_mul hh, _root_.smul_apply, smul_eq_mul]

theorem S_c_1_dataB_tangential_v1.Dbound (hcb : T_holo_fderiv_cauchy_bound) (F : C1Pt → ℂ)
    (y : C1Pt) (r N : ℝ) (hr : 0 < r) (hF : DifferentiableOn ℂ F (Metric.ball y r))
    (hN : ∀ z ∈ Metric.ball y r, ‖F z‖ ≤ N) (a : Fin 4) : ‖c1D a F y‖ ≤ N / r := by
  have hc := hcb
  unfold T_holo_fderiv_cauchy_bound at hc
  have hf := hc C1Pt F y r N hr hF hN
  have hs : ‖(Pi.single a (1 : ℂ) : C1Pt)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases hi : i = a
    · subst hi
      simp
    · rw [Pi.single_eq_of_ne hi]
      simp
  calc ‖c1D a F y‖ = ‖fderiv ℂ F y (Pi.single a 1)‖ := rfl
    _ ≤ ‖fderiv ℂ F y‖ * ‖(Pi.single a (1 : ℂ) : C1Pt)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ N / r * 1 := mul_le_mul hf hs (norm_nonneg _) ((norm_nonneg _).trans hf)
    _ = N / r := mul_one _

theorem S_c_1_dataB_tangential_v1 (h₁ : T_c_1_I1_calculus) (h₂ : T_c_1_I1_bound)
    (h₃ : T_c_1_partial_calculus) (h₄ : T_holo_fderiv_cauchy_bound) :
    T_c_1_dataB_tangential := by
  have hI := h₁
  unfold T_c_1_I1_calculus at hI
  have hIB := h₂
  unfold T_c_1_I1_bound at hIB
  have hpc := h₃
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_dataB_tangential
  intro R M T hR hT hTM
  have hU : IsOpen (c1Polydisc R) := Metric.isOpen_ball
  have hM : 0 ≤ M := (norm_nonneg _).trans (hTM 0 (Metric.mem_ball_self hR))
  obtain ⟨hs1, hs1M⟩ := S_c_1_dataB_tangential_v1.slice R M T hR hT hTM 1
  obtain ⟨hs2, hs2M⟩ := S_c_1_dataB_tangential_v1.slice R M T hR hT hTM 2
  obtain ⟨hs3, hs3M⟩ := S_c_1_dataB_tangential_v1.slice R M T hR hT hTM 3
  obtain ⟨hI2, hI2d, -⟩ := hI R _ hs2
  obtain ⟨hI3, hI3d, -⟩ := hI R _ hs3
  have hB12 : DifferentiableOn ℂ (c1DataB12 T) (c1Polydisc R) := hI2.const_mul 2
  have hB13 : DifferentiableOn ℂ (c1DataB13 T) (c1Polydisc R) := hI3.const_mul 2
  have hh : DifferentiableOn ℂ (fun x => 2 * c1Slice (c1Comp T 0 1) x -
      c1D 2 (c1DataB12 T) x - c1D 3 (c1DataB13 T) x) (c1Polydisc R) :=
    ((hs1.const_mul 2).fun_sub ((hpc _ _ hU hB12).1 2)).fun_sub ((hpc _ _ hU hB13).1 3)
  obtain ⟨hB11, hB11d, -⟩ := hI R _ hh
  -- `‖I_1 h (z)‖ ≤ N ‖z^1‖` on `D_R`
  have hI1 : ∀ (h : C1Pt → ℂ) (N : ℝ) (z : C1Pt), z ∈ c1Polydisc R →
      (∀ w ∈ c1Polydisc R, ‖h w‖ ≤ N) → ‖c1I1 h z‖ ≤ N * ‖z 1‖ := by
    intro h N z hz hN
    have := hIB 1 h N z (fun w hw => hN _ (S_c_1_dataB_tangential_v1.mem R z hz w hw))
    simpa using this
  have hB2 : ∀ z ∈ c1Polydisc R, ‖c1DataB12 T z‖ ≤ 2 * (M * ‖z 1‖) := by
    intro z hz
    show ‖2 * c1I1 (c1Slice (c1Comp T 0 2)) z‖ ≤ _
    rw [norm_mul, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (hI1 _ M z hz hs2M) (by norm_num)
  have hB3 : ∀ z ∈ c1Polydisc R, ‖c1DataB13 T z‖ ≤ 2 * (M * ‖z 1‖) := by
    intro z hz
    show ‖2 * c1I1 (c1Slice (c1Comp T 0 3)) z‖ ≤ _
    rw [norm_mul, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (hI1 _ M z hz hs3M) (by norm_num)
  have hz1 : ∀ z ∈ c1Polydisc R, ‖z 1‖ ≤ R := fun z hz =>
    ((norm_le_pi_norm z 1).trans_lt (mem_ball_zero_iff.mp hz)).le
  have hsub2 : c1Polydisc (R / 2) ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  have hball : ∀ y ∈ c1Polydisc (R / 2), Metric.ball y (R / 2) ⊆ c1Polydisc R := by
    intro y hy
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    have := mem_ball_zero_iff.mp hy
    linarith
  have hD : ∀ (F : C1Pt → ℂ) (a : Fin 4), DifferentiableOn ℂ F (c1Polydisc R) →
      (∀ z ∈ c1Polydisc R, ‖F z‖ ≤ 2 * (M * ‖z 1‖)) →
        ∀ y ∈ c1Polydisc (R / 2), ‖c1D a F y‖ ≤ 4 * M := by
    intro F a hF hFb y hy
    have hb := S_c_1_dataB_tangential_v1.Dbound h₄ F y (R / 2) (2 * (M * R)) (by linarith)
      (hF.mono (hball y hy)) (fun z hz => (hFb z (hball y hy hz)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz1 z (hball y hy hz)) hM)
          (by norm_num))) a
    have e : 2 * (M * R) / (R / 2) = 4 * M := by
      rw [div_eq_iff (half_pos hR).ne']
      ring
    exact hb.trans e.le
  have hhb : ∀ y ∈ c1Polydisc (R / 2), ‖2 * c1Slice (c1Comp T 0 1) y -
      c1D 2 (c1DataB12 T) y - c1D 3 (c1DataB13 T) y‖ ≤ 10 * M := by
    intro y hy
    have e1 : ‖2 * c1Slice (c1Comp T 0 1) y‖ ≤ 2 * M := by
      rw [norm_mul, Complex.norm_two]
      exact mul_le_mul_of_nonneg_left (hs1M y (hsub2 hy)) (by norm_num)
    have e2 := hD _ 2 hB12 hB2 y hy
    have e3 := hD _ 3 hB13 hB3 y hy
    calc _ ≤ ‖2 * c1Slice (c1Comp T 0 1) y - c1D 2 (c1DataB12 T) y‖ +
          ‖c1D 3 (c1DataB13 T) y‖ := norm_sub_le _ _
      _ ≤ ‖2 * c1Slice (c1Comp T 0 1) y‖ + ‖c1D 2 (c1DataB12 T) y‖ +
          ‖c1D 3 (c1DataB13 T) y‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 10 * M := by linarith
  refine ⟨hB12, hB13, hB11, fun x hx => ?_, fun x hx => ?_, fun x hx => hB11d x hx,
    fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have e := S_c_1_dataB_tangential_v1.Dmul 1 2 _ x (hI2.differentiableAt (hU.mem_nhds hx))
    rw [hI2d x hx] at e
    exact e
  · have e := S_c_1_dataB_tangential_v1.Dmul 1 2 _ x (hI3.differentiableAt (hU.mem_nhds hx))
    rw [hI3d x hx] at e
    exact e
  · have hx1 : ‖x 1‖ ≤ R / 2 := ((norm_le_pi_norm x 1).trans_lt (mem_ball_zero_iff.mp hx)).le
    have := hB2 x (hsub2 hx)
    nlinarith
  · have hx1 : ‖x 1‖ ≤ R / 2 := ((norm_le_pi_norm x 1).trans_lt (mem_ball_zero_iff.mp hx)).le
    have := hB3 x (hsub2 hx)
    nlinarith
  · have hx1 : ‖x 1‖ ≤ R / 2 := ((norm_le_pi_norm x 1).trans_lt (mem_ball_zero_iff.mp hx)).le
    have h2 : ‖c1DataB11 T x‖ ≤ 10 * M * ‖x 1‖ := by
      have := hIB 1 (fun z => 2 * c1Slice (c1Comp T 0 1) z - c1D 2 (c1DataB12 T) z -
        c1D 3 (c1DataB13 T) z) (10 * M) x
        (fun w hw => hhb _ (S_c_1_dataB_tangential_v1.mem _ x hx w hw))
      simp only [Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this
      exact this
    nlinarith [norm_nonneg (x 1)]

end ProjectiveTwistorEinsteinGerms.Cards
