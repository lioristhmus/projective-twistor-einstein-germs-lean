module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_terms
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_poisson_series_v2.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_poisson_series_v2.Dmul (a : Fin 4) (d : ℂ) (h : C1Pt → ℂ) (x : C1Pt)
    (hh : DifferentiableAt ℂ h x) : c1D a (fun y => d * h y) x = d * c1D a h x := by
  simp only [c1D]
  rw [fderiv_const_mul hh, _root_.smul_apply, smul_eq_mul]

theorem S_c_1_poisson_series_v2.lap_mul (hpc : T_c_1_partial_calculus) (U : Set C1Pt)
    (hU : IsOpen U) (h : C1Pt → ℂ) (hh : DifferentiableOn ℂ h U) (d : ℂ) (x : C1Pt)
    (hx : x ∈ U) : c1LapSpace (fun y => d * h y) x = d * c1LapSpace h x := by
  have hp := hpc
  unfold T_c_1_partial_calculus at hp
  have hD := (hp U h hU hh).1
  have key : ∀ a : Fin 4, c1D a (c1D a (fun y => d * h y)) x = d * c1D a (c1D a h) x := by
    intro a
    have e : ∀ y ∈ U, c1D a (fun y => d * h y) y = d * c1D a h y := fun y hy =>
      S_c_1_poisson_series_v2.Dmul a d h y (hh.differentiableAt (hU.mem_nhds hy))
    rw [S_c_1_poisson_series_v2.D_congr a U hU x hx _ _ e]
    exact S_c_1_poisson_series_v2.Dmul a d _ x ((hD a).differentiableAt (hU.mem_nhds hx))
  show c1D 1 (c1D 1 (fun y => d * h y)) x + (c1D 2 (c1D 2 (fun y => d * h y)) x +
      c1D 3 (c1D 3 (fun y => d * h y)) x) =
    d * (c1D 1 (c1D 1 h) x + (c1D 2 (c1D 2 h) x + c1D 3 (c1D 3 h) x))
  rw [key 1, key 2, key 3]
  ring

/-- Second partial derivatives of a series, by termwise differentiation twice. -/
theorem S_c_1_poisson_series_v2.series2 (hsf : T_holo_series_fderiv)
    (hpc : T_c_1_partial_calculus) (U : Set C1Pt) (hU : IsOpen U) (φ : ℕ → C1Pt → ℂ)
    (hφ : ∀ j, DifferentiableOn ℂ (φ j) U)
    (hloc : ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε, ‖φ i y‖ ≤ u i)
    (a : Fin 4) (x : C1Pt) (hx : x ∈ U) :
    c1D a (c1D a (fun y => ∑' j, φ j y)) x = ∑' j, c1D a (c1D a (φ j)) x ∧
      Summable (fun j => c1D a (c1D a (φ j)) x) := by
  have hs := hsf
  unfold T_holo_series_fderiv at hs
  have hp := hpc
  unfold T_c_1_partial_calculus at hp
  obtain ⟨hA, hB⟩ := hs C1Pt ℕ U φ hU hφ hloc
  have e1 : ∀ y ∈ U, c1D a (fun y => ∑' j, φ j y) y = ∑' j, c1D a (φ j) y :=
    fun y hy => hA y hy _
  have hψ : ∀ j, DifferentiableOn ℂ (c1D a (φ j)) U := fun j => (hp U (φ j) hU (hφ j)).1 a
  obtain ⟨hA2, hB2⟩ := hs C1Pt ℕ U (fun j => c1D a (φ j)) hU hψ (hB (Pi.single a 1))
  rw [S_c_1_poisson_series_v2.D_congr a U hU x hx _ (fun y => ∑' j, c1D a (φ j) y) e1]
  refine ⟨hA2 x hx _, ?_⟩
  obtain ⟨ε, hε, -, u, hu, hb⟩ := hB2 (Pi.single a 1) x hx
  exact Summable.of_norm_bounded hu (fun j => hb j x (Metric.mem_ball_self hε))

theorem S_c_1_poisson_series_v2.telescope (b c : ℕ → ℂ) (u : ℕ → ℝ) (hu : Summable u)
    (hbu : ∀ j, ‖b j‖ ≤ u j) (hc : ∀ j, c j = b (j + 1)) :
    ∑' j : ℕ, (-1 : ℂ) ^ j * (b j + c j) = b 0 := by
  have h1 : Summable (fun j => (-1 : ℂ) ^ j * b j) :=
    Summable.of_norm_bounded hu (fun j => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hbu j)
  have h2 : Summable (fun j => (-1 : ℂ) ^ j * c j) :=
    Summable.of_norm_bounded ((summable_nat_add_iff 1).2 hu) (fun j => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hc j]
      exact hbu (j + 1))
  have e : (fun j : ℕ => (-1 : ℂ) ^ j * (b j + c j)) =
      fun j => (-1 : ℂ) ^ j * b j + (-1 : ℂ) ^ j * c j := by
    funext j
    ring
  have e2 : ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * b (j + 1) = -∑' j : ℕ, (-1 : ℂ) ^ j * c j := by
    rw [← tsum_neg]
    congr 1
    funext j
    rw [hc j]
    ring
  rw [e, h1.tsum_add h2, h1.tsum_eq_zero_add, e2]
  simp

theorem S_c_1_poisson_series_v2.neg_one_pow_norm (j : ℕ) (z : ℂ) :
    ‖(-1 : ℂ) ^ j * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- The series `F = ∑ (-1)^j I_1^{2j+2} (Δ')^j g` on `D_{R/16}^4`. -/
theorem S_c_1_poisson_series_v2.core (hpt : T_c_1_poisson_terms) (hpb : T_c_1_poisson_bounds)
    (hsd : T_holo_series_differentiable) (hsf : T_holo_series_fderiv)
    (hpc : T_c_1_partial_calculus) (R M : ℝ) (g : C1Pt → ℂ) (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (c1Polydisc R)) (hgM : ∀ x ∈ c1Polydisc R, ‖g x‖ ≤ M) :
    DifferentiableOn ℂ (fun x => ∑' j : ℕ, (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) x)
        (c1Polydisc (R / 16)) ∧
      (∀ x ∈ c1Polydisc (R / 16), c1LapSpace
        (fun x => ∑' j : ℕ, (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) x) x = g x) ∧
      (∀ x ∈ c1Polydisc (R / 16),
        ‖∑' j : ℕ, (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) x‖ ≤
          4 * M * (R / 16) ^ 2 * 2) := by
  have hpt' := hpt
  unfold T_c_1_poisson_terms at hpt'
  have hpb' := hpb
  unfold T_c_1_poisson_bounds at hpb'
  have hsd' := hsd
  unfold T_holo_series_differentiable at hsd'
  have hU : IsOpen (c1Polydisc (R / 16)) := Metric.isOpen_ball
  have hsub : c1Polydisc (R / 16) ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  obtain ⟨hdiff, hlap⟩ := hpt' (R / 16) g (hg.mono hsub)
  have hbd := hpb' R M g hR hg hgM
  have hφ : ∀ j : ℕ, DifferentiableOn ℂ
      (fun y => (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y) (c1Polydisc (R / 16)) :=
    fun j => (hdiff (2 * j + 2) j).const_mul _
  have hloc : ∀ x ∈ c1Polydisc (R / 16), ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ c1Polydisc (R / 16) ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε,
        ‖(fun j y => (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y) i y‖ ≤ u i := by
    intro x hx
    have hx' : ‖x‖ < R / 16 := mem_ball_zero_iff.mp hx
    have hball : Metric.ball x (R / 16 - ‖x‖) ⊆ c1Polydisc (R / 16) := by
      apply Metric.ball_subset_ball'
      rw [dist_zero_right]
      linarith
    refine ⟨R / 16 - ‖x‖, by linarith, hball, fun j => 4 * M * (R / 16) ^ 2 * (1 / 2) ^ j,
      summable_geometric_two.mul_left _, fun j y hy => ?_⟩
    show ‖(-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y‖ ≤ _
    rw [S_c_1_poisson_series_v2.neg_one_pow_norm]
    exact (hbd j y (hball hy)).2
  refine ⟨(hsd' C1Pt ℕ _ _ hU hφ hloc).1, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨e1, s1⟩ := S_c_1_poisson_series_v2.series2 hsf hpc _ hU _ hφ hloc 1 x hx
    obtain ⟨e2, s2⟩ := S_c_1_poisson_series_v2.series2 hsf hpc _ hU _ hφ hloc 2 x hx
    obtain ⟨e3, s3⟩ := S_c_1_poisson_series_v2.series2 hsf hpc _ hU _ hφ hloc 3 x hx
    have hterm : ∀ j : ℕ,
        c1D 1 (c1D 1 (fun y => (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y)) x +
          (c1D 2 (c1D 2 (fun y => (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y)) x +
            c1D 3 (c1D 3 (fun y => (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y)) x) =
        (-1 : ℂ) ^ j * ((c1I1^[2 * j] (c1LapTan^[j] g)) x +
          (c1I1^[2 * j + 2] (c1LapTan^[j + 1] g)) x) := by
      intro j
      rw [← hlap j x hx]
      exact S_c_1_poisson_series_v2.lap_mul hpc _ hU _ (hdiff (2 * j + 2) j) _ x hx
    show c1D 1 (c1D 1 (fun y => ∑' j : ℕ,
        (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y)) x +
      (c1D 2 (c1D 2 (fun y => ∑' j : ℕ,
        (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y)) x +
      c1D 3 (c1D 3 (fun y => ∑' j : ℕ,
        (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) y)) x) = g x
    rw [e1, e2, e3, ← s2.tsum_add s3, ← s1.tsum_add (s2.add s3), tsum_congr hterm]
    exact S_c_1_poisson_series_v2.telescope
      (fun k => (c1I1^[2 * k] (c1LapTan^[k] g)) x)
      (fun k => (c1I1^[2 * k + 2] (c1LapTan^[k + 1] g)) x)
      (fun j => 4 * M * (1 / 2) ^ j) (summable_geometric_two.mul_left _)
      (fun j => (hbd j x hx).1)
      (fun j => by
        show (c1I1^[2 * j + 2] (c1LapTan^[j + 1] g)) x =
          (c1I1^[2 * (j + 1)] (c1LapTan^[j + 1] g)) x
        rw [mul_add_one])
  · refine tsum_of_norm_bounded (hasSum_geometric_two.mul_left (4 * M * (R / 16) ^ 2))
      (fun j => ?_)
    rw [S_c_1_poisson_series_v2.neg_one_pow_norm]
    exact (hbd j x hx).2

theorem S_c_1_poisson_series_v2 (h₁ : T_c_1_poisson_terms) (h₂ : T_c_1_poisson_bounds)
    (h₃ : T_holo_series_differentiable) (h₄ : T_holo_series_fderiv)
    (h₅ : T_c_1_partial_calculus) : T_c_1_poisson_series := by
  unfold T_c_1_poisson_series
  intro ε hε
  refine ⟨1 / 16, 1, by norm_num, by norm_num, one_pos, ?_⟩
  intro R M T hR hT hTM
  rw [show (1 : ℝ) / 16 * R = R / 16 by ring]
  have hU : IsOpen (c1Polydisc R) := Metric.isOpen_ball
  have hM : 0 ≤ M := (norm_nonneg _).trans (hTM 0 (Metric.mem_ball_self hR))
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
  have hg : DifferentiableOn ℂ (c1Slice (c1Comp T 0 0)) (c1Polydisc R) := by
    intro x hx
    have hTx : DifferentiableAt ℂ T (Function.update x 0 0) :=
      hT.differentiableAt (hU.mem_nhds (hupd x hx))
    have h00 : DifferentiableAt ℂ (fun y => T y 0 0) (Function.update x 0 0) :=
      differentiableAt_pi.1 (differentiableAt_pi.1 hTx 0) 0
    exact (h00.comp x (hP x)).differentiableWithinAt
  have hgM : ∀ x ∈ c1Polydisc R, ‖c1Slice (c1Comp T 0 0) x‖ ≤ M := by
    intro x hx
    show ‖T (Function.update x 0 0) 0 0‖ ≤ M
    exact (norm_le_pi_norm (T (Function.update x 0 0) 0) 0).trans
      ((norm_le_pi_norm (T (Function.update x 0 0)) 0).trans (hTM _ (hupd x hx)))
  obtain ⟨hFd, hFl, hFb⟩ :=
    S_c_1_poisson_series_v2.core h₁ h₂ h₃ h₄ h₅ R M _ hR hg hgM
  have hε2 : ‖(-2 : ℂ) * ε‖ = 2 := by
    rcases hε with h | h
    · rw [h, mul_one, norm_neg, Complex.norm_two]
    · rw [h, mul_neg, mul_one, neg_neg, Complex.norm_two]
  refine ⟨hFd.const_mul _, fun x hx => ?_, fun x hx => ?_⟩
  · show c1LapSpace (fun y => -2 * ε * ∑' j : ℕ,
      (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) y) x = _
    rw [S_c_1_poisson_series_v2.lap_mul h₅ _ Metric.isOpen_ball _ hFd _ x hx, hFl x hx]
    rfl
  · show ‖-2 * ε * ∑' j : ℕ,
      (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) x‖ ≤ _
    rw [norm_mul, hε2]
    have h1 := hFb x hx
    have h2 : 0 ≤ M * R ^ 2 := mul_nonneg hM (sq_nonneg R)
    nlinarith

end ProjectiveTwistorEinsteinGerms.Cards
