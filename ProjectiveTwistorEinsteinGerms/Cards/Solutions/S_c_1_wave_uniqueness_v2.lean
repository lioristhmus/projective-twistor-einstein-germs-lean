module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_wave_uniqueness_v2.D_sum (a : Fin 4) (x : C1Pt) (g : Fin 4 → C1Pt → ℂ)
    (k : Fin 4 → ℂ) (hg : ∀ i, DifferentiableAt ℂ (g i) x) :
    c1D a (fun y => ∑ i, k i * g i y) x = ∑ i, k i * c1D a (g i) x := by
  simp only [c1D]
  rw [fderiv_fun_sum fun i _ => (hg i).const_mul (k i)]
  simp [fderiv_const_mul, hg]

theorem S_c_1_wave_uniqueness_v2.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_wave_uniqueness_v2.D_zero (a : Fin 4) (x : C1Pt) :
    c1D a (fun _ => (0 : ℂ)) x = 0 := by
  simp [c1D]

/-- A partial derivative is the derivative along the coordinate line. -/
theorem S_c_1_wave_uniqueness_v2.D_line (F : C1Pt → ℂ) (x : C1Pt) (i : Fin 4)
    (hF : DifferentiableAt ℂ F x) :
    deriv (fun s : ℂ => F (x + s • (Pi.single i 1 : C1Pt))) 0 = c1D i F x := by
  have hg : HasDerivAt (fun s : ℂ => x + s • (Pi.single i 1 : C1Pt))
      ((1 : ℂ) • (Pi.single i 1 : C1Pt)) 0 :=
    ((hasDerivAt_id' (x := (0 : ℂ))).smul_const _).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [one_smul] at h
  exact h.deriv

/-- Spatial derivatives only see the values on the slice `x^0 = 0`. -/
theorem S_c_1_wave_uniqueness_v2.slice_D (U : Set C1Pt) (hU : IsOpen U) (f g : C1Pt → ℂ)
    (x : C1Pt) (hx : x ∈ U) (hx0 : x 0 = 0) (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (h : ∀ y ∈ U, y 0 = 0 → f y = g y) (i : Fin 4)
    (hi : i ≠ 0) : c1D i f x = c1D i g x := by
  rw [← S_c_1_wave_uniqueness_v2.D_line f x i hf, ← S_c_1_wave_uniqueness_v2.D_line g x i hg]
  apply Filter.EventuallyEq.deriv_eq
  have hcont : Continuous (fun s : ℂ => x + s • (Pi.single i 1 : C1Pt)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ s in nhds (0 : ℂ), x + s • (Pi.single i 1 : C1Pt) ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  filter_upwards [hmem] with s hs
  apply h _ hs
  simp [hx0, Ne.symm hi]

/-- The affine line `t ↦ (t, x^1, x^2, x^3)`. -/
theorem S_c_1_wave_uniqueness_v2.at_rep (x : C1Pt) (t : ℂ) :
    Function.update x 0 t = x + (t - x 0) • (Pi.single 0 1 : C1Pt) := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi]

theorem S_c_1_wave_uniqueness_v2.at_deriv (F : C1Pt → ℂ) (x : C1Pt) (t : ℂ)
    (hF : DifferentiableAt ℂ F (Function.update x 0 t)) :
    HasDerivAt (fun s => F (Function.update x 0 s)) (c1D 0 F (Function.update x 0 t)) t := by
  have hg : HasDerivAt (fun s : ℂ => x + (s - x 0) • (Pi.single 0 1 : C1Pt))
      ((1 : ℂ) • (Pi.single 0 1 : C1Pt)) t :=
    (((hasDerivAt_id' (x := t)).sub_const (x 0)).smul_const _).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq t hg (S_c_1_wave_uniqueness_v2.at_rep x t)
  rw [one_smul] at h
  have hfun : (fun s => F (Function.update x 0 s)) =
      F ∘ fun s : ℂ => x + (s - x 0) • (Pi.single 0 1 : C1Pt) := by
    funext s
    rw [Function.comp_apply, S_c_1_wave_uniqueness_v2.at_rep x s]
  rw [hfun]
  exact h

theorem S_c_1_wave_uniqueness_v2.at_mem (R : ℝ) (hR : 0 < R) (x : C1Pt)
    (hx : x ∈ c1Polydisc R) (t : ℂ) (ht : ‖t‖ < R) : Function.update x 0 t ∈ c1Polydisc R := by
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  show Function.update x 0 t ∈ Metric.ball 0 R
  rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
  intro i
  by_cases hi : i = 0
  · subst hi
    simpa using ht
  · rw [Function.update_of_ne hi]
    exact (norm_le_pi_norm x i).trans_lt hx'

theorem S_c_1_wave_uniqueness_v2 (h₁ : T_c_1_partial_calculus) : T_c_1_wave_uniqueness := by
  have hpc := h₁
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_wave_uniqueness
  intro ε hε R u hR hu hbox hinit
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  set U := c1Polydisc R
  have hU : IsOpen U := Metric.isOpen_ball
  set D : ℕ → C1Pt → ℂ := fun k => (c1D 0)^[k] u
  have hDs : ∀ k, D (k + 1) = c1D 0 (D k) := fun k =>
    Function.iterate_succ_apply' (c1D 0) k u
  have hDd : ∀ k, DifferentiableOn ℂ (D k) U := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih => rw [hDs k]; exact (hpc U _ hU ih).1 0
  have hat : ∀ k, ∀ y ∈ U, DifferentiableAt ℂ (D k) y := fun k y hy =>
    (hDd k).differentiableAt (hU.mem_nhds hy)
  -- `□` commutes with `∂_0`.
  have hboxk : ∀ k, ∀ y ∈ U, c1Box ε (D k) y = 0 := by
    intro k
    induction k with
    | zero => exact hbox
    | succ k ih =>
      intro y hy
      rw [hDs k]
      show ∑ a, c1EtaInv ε a * c1D a (c1D a (c1D 0 (D k))) y = 0
      have hsw : ∀ a, c1D a (c1D a (c1D 0 (D k))) y = c1D 0 (c1D a (c1D a (D k))) y := by
        intro a
        rw [S_c_1_wave_uniqueness_v2.D_congr a U hU y hy _ (c1D 0 (c1D a (D k)))
          fun z hz => (hpc U _ hU (hDd k)).2 a 0 z hz]
        exact (hpc U _ hU ((hpc U _ hU (hDd k)).1 a)).2 a 0 y hy
      simp only [hsw]
      rw [← S_c_1_wave_uniqueness_v2.D_sum 0 y (fun a => c1D a (c1D a (D k))) (c1EtaInv ε)
        fun a => ((hpc U _ hU ((hpc U _ hU (hDd k)).1 a)).1 a).differentiableAt
          (hU.mem_nhds hy)]
      rw [S_c_1_wave_uniqueness_v2.D_congr 0 U hU y hy
        (fun z => ∑ a, c1EtaInv ε a * c1D a (c1D a (D k)) z) (fun _ => 0) ih]
      exact S_c_1_wave_uniqueness_v2.D_zero 0 y
  -- All time derivatives vanish on the slice.
  have hspatial : ∀ k, (∀ y ∈ U, y 0 = 0 → D k y = 0) → ∀ (i : Fin 3), ∀ y ∈ U, y 0 = 0 →
      c1D i.succ (c1D i.succ (D k)) y = 0 := by
    intro k hk i y hy hy0
    have h1 : ∀ z ∈ U, z 0 = 0 → c1D i.succ (D k) z = (fun _ => (0 : ℂ)) z := by
      intro z hz hz0
      rw [S_c_1_wave_uniqueness_v2.slice_D U hU (D k) (fun _ => 0) z hz hz0 (hat k z hz)
        (differentiableAt_const 0) hk i.succ (Fin.succ_ne_zero i)]
      exact S_c_1_wave_uniqueness_v2.D_zero _ _
    rw [S_c_1_wave_uniqueness_v2.slice_D U hU (c1D i.succ (D k)) (fun _ => 0) y hy hy0
      (((hpc U _ hU (hDd k)).1 i.succ).differentiableAt (hU.mem_nhds hy))
      (differentiableAt_const 0) h1 i.succ (Fin.succ_ne_zero i)]
    exact S_c_1_wave_uniqueness_v2.D_zero _ _
  have hslice : ∀ k, (∀ y ∈ U, y 0 = 0 → D k y = 0) ∧ (∀ y ∈ U, y 0 = 0 → D (k + 1) y = 0) := by
    intro k
    induction k with
    | zero => exact ⟨fun y hy hy0 => (hinit y hy hy0).1, fun y hy hy0 => (hinit y hy hy0).2⟩
    | succ k ih =>
      refine ⟨ih.2, fun y hy hy0 => ?_⟩
      have hb := hboxk k y hy
      have hsplit : c1Box ε (D k) y = c1EtaInv ε 0 * c1D 0 (c1D 0 (D k)) y +
          ∑ i : Fin 3, c1EtaInv ε i.succ * c1D i.succ (c1D i.succ (D k)) y := by
        show ∑ a, c1EtaInv ε a * c1D a (c1D a (D k)) y = _
        exact Fin.sum_univ_succ (n := 3) _
      have hz : ∀ i : Fin 3, c1D i.succ (c1D i.succ (D k)) y = 0 := fun i =>
        hspatial k ih.1 i y hy hy0
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at hsplit
      rw [hsplit] at hb
      rw [hDs (k + 1), hDs k]
      have hw : c1EtaInv ε 0 ≠ 0 := inv_ne_zero hε0
      exact (mul_eq_zero.mp hb).resolve_left hw
  -- Taylor expansion in the time variable.
  intro x hx
  set φ : ℂ → ℂ := fun t => u (Function.update x 0 t)
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hiter : ∀ k, ∀ t : ℂ, ‖t‖ < R → iteratedDeriv k φ t = D k (Function.update x 0 t) := by
    intro k
    induction k with
    | zero => intro t _; exact congrFun iteratedDeriv_zero t
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k φ =ᶠ[nhds t] fun s => D k (Function.update x 0 s) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht)] with s hs
        exact ih s (mem_ball_zero_iff.mp hs)
      rw [hev.deriv_eq, (S_c_1_wave_uniqueness_v2.at_deriv (D k) x t (hat k _
        (S_c_1_wave_uniqueness_v2.at_mem R hR x hx t ht))).deriv, hDs k]
  have hφ : DifferentiableOn ℂ φ (Metric.ball 0 R) := fun t ht =>
    (S_c_1_wave_uniqueness_v2.at_deriv u x t (hat 0 _ (S_c_1_wave_uniqueness_v2.at_mem R hR x hx
      t (mem_ball_zero_iff.mp ht)))).differentiableAt.differentiableWithinAt
  have hterm : ∀ n, iteratedDeriv n φ 0 = 0 := by
    intro n
    rw [hiter n 0 (by simpa using hR)]
    refine (hslice n).1 _ (S_c_1_wave_uniqueness_v2.at_mem R hR x hx 0 (by simpa using hR)) ?_
    simp
  have hz : x 0 ∈ Metric.ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((norm_le_pi_norm x 0).trans_lt hx')
  have hs := Complex.hasSum_taylorSeries_on_ball hφ hz
  simp only [hterm, smul_zero] at hs
  have h0 : φ (x 0) = 0 := hs.unique hasSum_zero
  have hxx : Function.update x 0 (x 0) = x := Function.update_eq_self 0 x
  rw [← hxx]
  exact h0

end ProjectiveTwistorEinsteinGerms.Cards
