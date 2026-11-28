module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_constraint_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_dataB_tangential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_constraint_data_v1.ite_t {p : Prop} [Decidable p] (hp : p) (u v : ℂ) :
    (if p then u else v) = u := by
  simp [hp]

theorem S_c_1_constraint_data_v1.ite_f {p : Prop} [Decidable p] (hp : ¬p) (u v : ℂ) :
    (if p then u else v) = v := by
  simp [hp]

theorem S_c_1_constraint_data_v1.D_zero (a : Fin 4) (x : C1Pt) :
    c1D a (fun _ : C1Pt => (0 : ℂ)) x = 0 := by
  simp [c1D]

theorem S_c_1_constraint_data_v1.lap_zero (x : C1Pt) :
    c1LapSpace (fun _ : C1Pt => (0 : ℂ)) x = 0 := by
  have hz : ∀ a : Fin 4, c1D a (fun _ : C1Pt => (0 : ℂ)) = fun _ => 0 :=
    fun a => funext fun y => S_c_1_constraint_data_v1.D_zero a y
  show c1D 1 (c1D 1 (fun _ : C1Pt => (0 : ℂ))) x + (c1D 2 (c1D 2 (fun _ : C1Pt => (0 : ℂ))) x +
    c1D 3 (c1D 3 (fun _ : C1Pt => (0 : ℂ))) x) = 0
  rw [hz 1, hz 2, hz 3, S_c_1_constraint_data_v1.D_zero, S_c_1_constraint_data_v1.D_zero,
    S_c_1_constraint_data_v1.D_zero]
  ring

theorem S_c_1_constraint_data_v1.Dmul (a : Fin 4) (d : ℂ) (h : C1Pt → ℂ) (x : C1Pt)
    (hh : DifferentiableAt ℂ h x) : c1D a (fun y => d * h y) x = d * c1D a h x := by
  simp only [c1D]
  rw [fderiv_const_mul hh, _root_.smul_apply, smul_eq_mul]

theorem S_c_1_constraint_data_v1.Dbound (hcb : T_holo_fderiv_cauchy_bound) (F : C1Pt → ℂ)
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

theorem S_c_1_constraint_data_v1.Acomp_diag (ε : ℂ) (T : C1Field) (k : Fin 4) (hk : k ≠ 0) :
    c1Comp (c1DataA ε T) k k = c1PoissonF ε T :=
  funext fun _ => S_c_1_constraint_data_v1.ite_t ⟨rfl, hk⟩ _ _

theorem S_c_1_constraint_data_v1.Acomp_off (ε : ℂ) (T : C1Field) (a b : Fin 4)
    (h : ¬(a = b ∧ a ≠ 0)) : c1Comp (c1DataA ε T) a b = fun _ => 0 :=
  funext fun _ => S_c_1_constraint_data_v1.ite_f h _ _

theorem S_c_1_constraint_data_v1.Ashape (ε : ℂ) (T : C1Field) (a b : Fin 4) :
    (fun x => c1DataA ε T x a b) = c1PoissonF ε T ∨ (fun x => c1DataA ε T x a b) = fun _ => 0 := by
  by_cases h : a = b ∧ a ≠ 0
  · exact Or.inl (funext fun _ => S_c_1_constraint_data_v1.ite_t h _ _)
  · exact Or.inr (funext fun _ => S_c_1_constraint_data_v1.ite_f h _ _)

/-- Pointwise values of `B` along the `if` chain of its definition. -/
theorem S_c_1_constraint_data_v1.Bval (ε : ℂ) (T : C1Field) (x : C1Pt) (a b : Fin 4) :
    ((a = 0 ∧ b = 0) → c1DataB ε T x a b = 0) ∧
    (¬(a = 0 ∧ b = 0) → a = 0 → c1DataB ε T x a b = -ε * c1D b (c1PoissonF ε T) x) ∧
    (¬(a = 0 ∧ b = 0) → ¬a = 0 → b = 0 → c1DataB ε T x a b = -ε * c1D a (c1PoissonF ε T) x) ∧
    (¬(a = 0 ∧ b = 0) → ¬a = 0 → ¬b = 0 → (a = 1 ∧ b = 1) → c1DataB ε T x a b = c1DataB11 T x) ∧
    (¬(a = 0 ∧ b = 0) → ¬a = 0 → ¬b = 0 → ¬(a = 1 ∧ b = 1) →
      ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) → c1DataB ε T x a b = c1DataB12 T x) ∧
    (¬(a = 0 ∧ b = 0) → ¬a = 0 → ¬b = 0 → ¬(a = 1 ∧ b = 1) →
      ¬((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) → ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) →
        c1DataB ε T x a b = c1DataB13 T x) ∧
    (¬(a = 0 ∧ b = 0) → ¬a = 0 → ¬b = 0 → ¬(a = 1 ∧ b = 1) →
      ¬((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) → ¬((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) →
        c1DataB ε T x a b = 0) := by
  have t := @S_c_1_constraint_data_v1.ite_t
  have f := @S_c_1_constraint_data_v1.ite_f
  refine ⟨fun h1 => t h1 _ _, fun h1 h2 => (f h1 _ _).trans (t h2 _ _),
    fun h1 h2 h3 => (f h1 _ _).trans ((f h2 _ _).trans (t h3 _ _)),
    fun h1 h2 h3 h4 => (f h1 _ _).trans ((f h2 _ _).trans ((f h3 _ _).trans (t h4 _ _))),
    fun h1 h2 h3 h4 h5 => (f h1 _ _).trans ((f h2 _ _).trans ((f h3 _ _).trans
      ((f h4 _ _).trans (t h5 _ _)))),
    fun h1 h2 h3 h4 h5 h6 => (f h1 _ _).trans ((f h2 _ _).trans ((f h3 _ _).trans
      ((f h4 _ _).trans ((f h5 _ _).trans (t h6 _ _))))),
    fun h1 h2 h3 h4 h5 h6 => (f h1 _ _).trans ((f h2 _ _).trans ((f h3 _ _).trans
      ((f h4 _ _).trans ((f h5 _ _).trans (f h6 _ _)))))⟩

theorem S_c_1_constraint_data_v1.Bshape (ε : ℂ) (T : C1Field) (a b : Fin 4) :
    (fun x => c1DataB ε T x a b) = (fun _ => (0 : ℂ)) ∨
    (fun x => c1DataB ε T x a b) = (fun x => -ε * c1D b (c1PoissonF ε T) x) ∨
    (fun x => c1DataB ε T x a b) = (fun x => -ε * c1D a (c1PoissonF ε T) x) ∨
    (fun x => c1DataB ε T x a b) = c1DataB11 T ∨
    (fun x => c1DataB ε T x a b) = c1DataB12 T ∨
    (fun x => c1DataB ε T x a b) = c1DataB13 T := by
  have V := fun x => S_c_1_constraint_data_v1.Bval ε T x a b
  by_cases h1 : a = 0 ∧ b = 0
  · exact Or.inl (funext fun x => (V x).1 h1)
  by_cases h2 : a = 0
  · exact Or.inr (Or.inl (funext fun x => (V x).2.1 h1 h2))
  by_cases h3 : b = 0
  · exact Or.inr (Or.inr (Or.inl (funext fun x => (V x).2.2.1 h1 h2 h3)))
  by_cases h4 : a = 1 ∧ b = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl (funext fun x => (V x).2.2.2.1 h1 h2 h3 h4))))
  by_cases h5 : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (funext fun x => (V x).2.2.2.2.1 h1 h2 h3 h4 h5)))))
  by_cases h6 : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (funext fun x => (V x).2.2.2.2.2.1 h1 h2 h3 h4 h5 h6)))))
  · exact Or.inl (funext fun x => (V x).2.2.2.2.2.2 h1 h2 h3 h4 h5 h6)

theorem S_c_1_constraint_data_v1 (h₁ : T_c_1_poisson_series) (h₂ : T_c_1_dataB_tangential)
    (h₃ : T_c_1_partial_calculus) (h₄ : T_holo_fderiv_cauchy_bound) :
    T_c_1_constraint_data := by
  have hps := h₁
  unfold T_c_1_poisson_series at hps
  have htg := h₂
  unfold T_c_1_dataB_tangential at htg
  have hpc := h₃
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_constraint_data
  intro ε hε
  obtain ⟨c₀, C₀, hc₀, hc₀1, hC₀, hP⟩ := hps ε hε
  have hε0 : ε ≠ 0 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hεsq : ε * ε = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hεn : ‖ε‖ = 1 := by
    rcases hε with h | h <;> rw [h] <;> simp
  have hinv : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε0
  have hq : 0 < 2 * C₀ / c₀ := div_pos (by linarith) hc₀
  refine ⟨c₀ / 2, C₀ + 2 * C₀ / c₀ + 5, half_pos hc₀, by linarith, by linarith, ?_⟩
  intro R M T hR hT hTM
  have hM : 0 ≤ M := (norm_nonneg _).trans (hTM 0 (Metric.mem_ball_self hR))
  obtain ⟨hfd, hfl, hfb⟩ := hP R M T hR hT hTM
  obtain ⟨hB12, hB13, hB11, hd12, hd13, hd11, hbnd⟩ := htg R M T hR hT hTM
  have hU0 : IsOpen (c1Polydisc (c₀ * R)) := Metric.isOpen_ball
  have hcR : 0 < c₀ * R := mul_pos hc₀ hR
  have hsub0 : c1Polydisc (c₀ / 2 * R) ⊆ c1Polydisc (c₀ * R) :=
    Metric.ball_subset_ball (by linarith)
  have hsubR : c1Polydisc (c₀ / 2 * R) ⊆ c1Polydisc R :=
    Metric.ball_subset_ball (by nlinarith)
  have hsub2 : c1Polydisc (c₀ / 2 * R) ⊆ c1Polydisc (R / 2) :=
    Metric.ball_subset_ball (by nlinarith)
  have hDf := (hpc _ _ hU0 hfd).1
  have hDfx : ∀ a : Fin 4, ∀ x ∈ c1Polydisc (c₀ / 2 * R),
      DifferentiableAt ℂ (c1D a (c1PoissonF ε T)) x :=
    fun a x hx => (hDf a).differentiableAt (hU0.mem_nhds (hsub0 hx))
  -- bounds
  have hDfb : ∀ a : Fin 4, ∀ x ∈ c1Polydisc (c₀ / 2 * R),
      ‖c1D a (c1PoissonF ε T) x‖ ≤ 2 * C₀ / c₀ * R * M := by
    intro a x hx
    have hball : Metric.ball x (c₀ / 2 * R) ⊆ c1Polydisc (c₀ * R) := by
      apply Metric.ball_subset_ball'
      rw [dist_zero_right]
      have := mem_ball_zero_iff.mp hx
      linarith
    have hb := S_c_1_constraint_data_v1.Dbound h₄ _ x (c₀ / 2 * R) (C₀ * R ^ 2 * M)
      (by linarith) (hfd.mono hball) (fun z hz => hfb z (hball hz)) a
    have hcc : c₀ / c₀ = 1 := div_self hc₀.ne'
    have e : C₀ * R ^ 2 * M / (c₀ / 2 * R) = 2 * C₀ / c₀ * R * M := by
      rw [div_eq_iff (by linarith : c₀ / 2 * R ≠ 0)]
      linear_combination (-(C₀ * R ^ 2 * M)) * hcc
    exact hb.trans e.le
  have hRM : 0 ≤ R * M := mul_nonneg hR.le hM
  have hKB : 0 ≤ (C₀ + 2 * C₀ / c₀ + 5) * R * M := by
    have : 0 ≤ C₀ + 2 * C₀ / c₀ + 5 := by linarith
    nlinarith
  have hle : ∀ t : ℝ, t ≤ C₀ + 2 * C₀ / c₀ + 5 → t * R * M ≤ (C₀ + 2 * C₀ / c₀ + 5) * R * M :=
    fun t ht => by nlinarith
  have hAd : DifferentiableOn ℂ (c1DataA ε T) (c1Polydisc (c₀ / 2 * R)) := by
    refine differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_
    show DifferentiableOn ℂ (fun x => c1DataA ε T x a b) _
    rcases S_c_1_constraint_data_v1.Ashape ε T a b with h | h
    · rw [h]
      exact hfd.mono hsub0
    · rw [h]
      exact differentiableOn_const 0
  have hBd : DifferentiableOn ℂ (c1DataB ε T) (c1Polydisc (c₀ / 2 * R)) := by
    refine differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_
    show DifferentiableOn ℂ (fun x => c1DataB ε T x a b) _
    rcases S_c_1_constraint_data_v1.Bshape ε T a b with h | h | h | h | h | h <;> rw [h]
    · exact differentiableOn_const 0
    · exact ((hDf b).const_mul (-ε)).mono hsub0
    · exact ((hDf a).const_mul (-ε)).mono hsub0
    · exact hB11.mono hsubR
    · exact hB12.mono hsubR
    · exact hB13.mono hsubR
  have hAb : ∀ x ∈ c1Polydisc (c₀ / 2 * R),
      ‖c1DataA ε T x‖ ≤ (C₀ + 2 * C₀ / c₀ + 5) * R ^ 2 * M := by
    intro x hx
    have hK : 0 ≤ (C₀ + 2 * C₀ / c₀ + 5) * R ^ 2 * M := by
      have : 0 ≤ C₀ + 2 * C₀ / c₀ + 5 := by linarith
      positivity
    refine (pi_norm_le_iff_of_nonneg hK).2 fun a => (pi_norm_le_iff_of_nonneg hK).2 fun b => ?_
    rcases S_c_1_constraint_data_v1.Ashape ε T a b with h | h
    · rw [show c1DataA ε T x a b = c1PoissonF ε T x from congrFun h x]
      refine (hfb x (hsub0 hx)).trans ?_
      have : C₀ ≤ C₀ + 2 * C₀ / c₀ + 5 := by linarith
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      nlinarith
    · rw [show c1DataA ε T x a b = 0 from congrFun h x, norm_zero]
      exact hK
  have hBb : ∀ x ∈ c1Polydisc (c₀ / 2 * R),
      ‖c1DataB ε T x‖ ≤ (C₀ + 2 * C₀ / c₀ + 5) * R * M := by
    intro x hx
    obtain ⟨b12, b13, b11⟩ := hbnd x (hsub2 hx)
    refine (pi_norm_le_iff_of_nonneg hKB).2 fun a => (pi_norm_le_iff_of_nonneg hKB).2 fun b => ?_
    have hneg : ∀ z : ℂ, ‖-ε * z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_neg, hεn, one_mul]
    rcases S_c_1_constraint_data_v1.Bshape ε T a b with h | h | h | h | h | h
    · rw [show c1DataB ε T x a b = 0 from congrFun h x, norm_zero]
      exact hKB
    · rw [show c1DataB ε T x a b = -ε * c1D b (c1PoissonF ε T) x from congrFun h x, hneg]
      exact (hDfb b x hx).trans (hle _ (by linarith))
    · rw [show c1DataB ε T x a b = -ε * c1D a (c1PoissonF ε T) x from congrFun h x, hneg]
      exact (hDfb a x hx).trans (hle _ (by linarith))
    · rw [show c1DataB ε T x a b = c1DataB11 T x from congrFun h x]
      exact b11.trans (by nlinarith)
    · rw [show c1DataB ε T x a b = c1DataB12 T x from congrFun h x]
      exact b12.trans (by nlinarith)
    · rw [show c1DataB ε T x a b = c1DataB13 T x from congrFun h x]
      exact b13.trans (by nlinarith)
  refine ⟨hAd, hBd, hAb, hBb, fun x hx b => ?_, fun x hx b => ?_⟩
  · have V := fun a b => S_c_1_constraint_data_v1.Bval ε T x a b
    rw [Fin.sum_univ_three]
    fin_cases b
    · show ε⁻¹ * c1DataB ε T x 0 0 + (c1D 1 (c1Comp (c1DataA ε T) 1 0) x +
        c1D 2 (c1Comp (c1DataA ε T) 2 0) x + c1D 3 (c1Comp (c1DataA ε T) 3 0) x) = 0
      rw [(V 0 0).1 (by decide), S_c_1_constraint_data_v1.Acomp_off ε T 1 0 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 2 0 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 3 0 (by decide), S_c_1_constraint_data_v1.D_zero,
        S_c_1_constraint_data_v1.D_zero, S_c_1_constraint_data_v1.D_zero]
      ring
    · show ε⁻¹ * c1DataB ε T x 0 1 + (c1D 1 (c1Comp (c1DataA ε T) 1 1) x +
        c1D 2 (c1Comp (c1DataA ε T) 2 1) x + c1D 3 (c1Comp (c1DataA ε T) 3 1) x) = 0
      rw [(V 0 1).2.1 (by decide) rfl, S_c_1_constraint_data_v1.Acomp_diag ε T 1 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 2 1 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 3 1 (by decide), S_c_1_constraint_data_v1.D_zero,
        S_c_1_constraint_data_v1.D_zero]
      linear_combination (-(c1D 1 (c1PoissonF ε T) x)) * hinv
    · show ε⁻¹ * c1DataB ε T x 0 2 + (c1D 1 (c1Comp (c1DataA ε T) 1 2) x +
        c1D 2 (c1Comp (c1DataA ε T) 2 2) x + c1D 3 (c1Comp (c1DataA ε T) 3 2) x) = 0
      rw [(V 0 2).2.1 (by decide) rfl, S_c_1_constraint_data_v1.Acomp_diag ε T 2 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 1 2 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 3 2 (by decide), S_c_1_constraint_data_v1.D_zero,
        S_c_1_constraint_data_v1.D_zero]
      linear_combination (-(c1D 2 (c1PoissonF ε T) x)) * hinv
    · show ε⁻¹ * c1DataB ε T x 0 3 + (c1D 1 (c1Comp (c1DataA ε T) 1 3) x +
        c1D 2 (c1Comp (c1DataA ε T) 2 3) x + c1D 3 (c1Comp (c1DataA ε T) 3 3) x) = 0
      rw [(V 0 3).2.1 (by decide) rfl, S_c_1_constraint_data_v1.Acomp_diag ε T 3 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 1 3 (by decide),
        S_c_1_constraint_data_v1.Acomp_off ε T 2 3 (by decide), S_c_1_constraint_data_v1.D_zero,
        S_c_1_constraint_data_v1.D_zero]
      linear_combination (-(c1D 3 (c1PoissonF ε T) x)) * hinv
  · have hxR : x ∈ c1Polydisc R := hsubR hx
    have Bk0 : ∀ k : Fin 4, k ≠ 0 →
        c1Comp (c1DataB ε T) k 0 = fun y => -ε * c1D k (c1PoissonF ε T) y := fun k hk =>
      funext fun y => (S_c_1_constraint_data_v1.Bval ε T y k 0).2.2.1
        (fun h => hk h.1) hk rfl
    rw [Fin.sum_univ_three]
    fin_cases b
    · show -c1LapSpace (c1Comp (c1DataA ε T) 0 0) x - 2 * T (c1AtTime 0 x) 0 0 +
        (c1D 1 (c1Comp (c1DataB ε T) 1 0) x + c1D 2 (c1Comp (c1DataB ε T) 2 0) x +
          c1D 3 (c1Comp (c1DataB ε T) 3 0) x) = 0
      have hl : c1D 1 (c1D 1 (c1PoissonF ε T)) x + (c1D 2 (c1D 2 (c1PoissonF ε T)) x +
          c1D 3 (c1D 3 (c1PoissonF ε T)) x) = -2 * ε * T (c1AtTime 0 x) 0 0 :=
        hfl x (hsub0 hx)
      rw [S_c_1_constraint_data_v1.Acomp_off ε T 0 0 (by decide),
        S_c_1_constraint_data_v1.lap_zero, Bk0 1 (by decide), Bk0 2 (by decide),
        Bk0 3 (by decide), S_c_1_constraint_data_v1.Dmul 1 (-ε) _ x (hDfx 1 x hx),
        S_c_1_constraint_data_v1.Dmul 2 (-ε) _ x (hDfx 2 x hx),
        S_c_1_constraint_data_v1.Dmul 3 (-ε) _ x (hDfx 3 x hx)]
      linear_combination (-ε) * hl + 2 * T (c1AtTime 0 x) 0 0 * hεsq
    · show -c1LapSpace (c1Comp (c1DataA ε T) 0 1) x - 2 * T (c1AtTime 0 x) 0 1 +
        (c1D 1 (c1Comp (c1DataB ε T) 1 1) x + c1D 2 (c1Comp (c1DataB ε T) 2 1) x +
          c1D 3 (c1Comp (c1DataB ε T) 3 1) x) = 0
      have e11 : c1Comp (c1DataB ε T) 1 1 = c1DataB11 T := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 1 1).2.2.2.1 (by decide) (by decide) (by decide)
          (by decide)
      have e21 : c1Comp (c1DataB ε T) 2 1 = c1DataB12 T := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 2 1).2.2.2.2.1 (by decide) (by decide) (by decide)
          (by decide) (by decide)
      have e31 : c1Comp (c1DataB ε T) 3 1 = c1DataB13 T := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 3 1).2.2.2.2.2.1 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      rw [S_c_1_constraint_data_v1.Acomp_off ε T 0 1 (by decide),
        S_c_1_constraint_data_v1.lap_zero, e11, e21, e31, hd11 x hxR]
      ring
    · show -c1LapSpace (c1Comp (c1DataA ε T) 0 2) x - 2 * T (c1AtTime 0 x) 0 2 +
        (c1D 1 (c1Comp (c1DataB ε T) 1 2) x + c1D 2 (c1Comp (c1DataB ε T) 2 2) x +
          c1D 3 (c1Comp (c1DataB ε T) 3 2) x) = 0
      have e12 : c1Comp (c1DataB ε T) 1 2 = c1DataB12 T := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 1 2).2.2.2.2.1 (by decide) (by decide) (by decide)
          (by decide) (by decide)
      have e22 : c1Comp (c1DataB ε T) 2 2 = fun _ => 0 := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 2 2).2.2.2.2.2.2 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      have e32 : c1Comp (c1DataB ε T) 3 2 = fun _ => 0 := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 3 2).2.2.2.2.2.2 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      rw [S_c_1_constraint_data_v1.Acomp_off ε T 0 2 (by decide),
        S_c_1_constraint_data_v1.lap_zero, e12, e22, e32, hd12 x hxR,
        S_c_1_constraint_data_v1.D_zero, S_c_1_constraint_data_v1.D_zero]
      ring
    · show -c1LapSpace (c1Comp (c1DataA ε T) 0 3) x - 2 * T (c1AtTime 0 x) 0 3 +
        (c1D 1 (c1Comp (c1DataB ε T) 1 3) x + c1D 2 (c1Comp (c1DataB ε T) 2 3) x +
          c1D 3 (c1Comp (c1DataB ε T) 3 3) x) = 0
      have e13 : c1Comp (c1DataB ε T) 1 3 = c1DataB13 T := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 1 3).2.2.2.2.2.1 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      have e23 : c1Comp (c1DataB ε T) 2 3 = fun _ => 0 := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 2 3).2.2.2.2.2.2 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      have e33 : c1Comp (c1DataB ε T) 3 3 = fun _ => 0 := funext fun y =>
        (S_c_1_constraint_data_v1.Bval ε T y 3 3).2.2.2.2.2.2 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      rw [S_c_1_constraint_data_v1.Acomp_off ε T 0 3 (by decide),
        S_c_1_constraint_data_v1.lap_zero, e13, e23, e33, hd13 x hxR,
        S_c_1_constraint_data_v1.D_zero, S_c_1_constraint_data_v1.D_zero]
      ring

end ProjectiveTwistorEinsteinGerms.Cards
