module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_iterate_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_iterate_bounds_v1.single_norm (a : Fin 4) :
    ‖(Pi.single a (1 : ℂ) : C1Pt)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = a
  · subst h
    simp
  · simp [h]

theorem S_c_1_iterate_bounds_v1.sub_ball (y z : C1Pt) (ρ δ : ℝ)
    (hz : z ∈ Metric.ball y (ρ - δ)) : Metric.ball z δ ⊆ Metric.ball y ρ := by
  apply Metric.ball_subset_ball'
  have := Metric.mem_ball.1 hz
  linarith

theorem S_c_1_iterate_bounds_v1.d1 (hc : T_holo_fderiv_cauchy_bound) (g : C1Pt → ℂ)
    (z : C1Pt) (δ N : ℝ) (hδ : 0 < δ) (hg : DifferentiableOn ℂ g (Metric.ball z δ))
    (hN : ∀ w ∈ Metric.ball z δ, ‖g w‖ ≤ N) (a : Fin 4) : ‖c1D a g z‖ ≤ N / δ := by
  have hc' := hc
  unfold T_holo_fderiv_cauchy_bound at hc'
  have h := hc' C1Pt g z δ N hδ hg hN
  calc ‖c1D a g z‖ = ‖fderiv ℂ g z (Pi.single a 1)‖ := rfl
    _ ≤ ‖fderiv ℂ g z‖ * ‖(Pi.single a (1 : ℂ) : C1Pt)‖ := (fderiv ℂ g z).le_opNorm _
    _ ≤ ‖fderiv ℂ g z‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (S_c_1_iterate_bounds_v1.single_norm a)
    _ ≤ N / δ := h

theorem S_c_1_iterate_bounds_v1.d2 (hc : T_holo_fderiv_cauchy_bound)
    (hpc : T_c_1_partial_calculus) (g : C1Pt → ℂ) (z : C1Pt) (δ N : ℝ) (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ g (Metric.ball z δ)) (hN : ∀ w ∈ Metric.ball z δ, ‖g w‖ ≤ N)
    (a : Fin 4) : ‖c1D a (c1D a g) z‖ ≤ N / (δ / 2) / (δ / 2) := by
  have hpc' := hpc
  unfold T_c_1_partial_calculus at hpc'
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsub : ∀ w ∈ Metric.ball z (δ / 2), Metric.ball w (δ / 2) ⊆ Metric.ball z δ :=
    fun w hw => S_c_1_iterate_bounds_v1.sub_ball z w δ (δ / 2) (by
      have : δ - δ / 2 = δ / 2 := by ring
      rw [this]
      exact hw)
  have hh : DifferentiableOn ℂ (c1D a g) (Metric.ball z δ) :=
    (hpc' _ g Metric.isOpen_ball hg).1 a
  refine S_c_1_iterate_bounds_v1.d1 hc (c1D a g) z (δ / 2) (N / (δ / 2)) hδ2
    (hh.mono (Metric.ball_subset_ball (by linarith))) (fun w hw => ?_) a
  exact S_c_1_iterate_bounds_v1.d1 hc g w (δ / 2) N hδ2 (hg.mono (hsub w hw))
    (fun v hv => hN v (hsub w hw hv)) a

theorem S_c_1_iterate_bounds_v1.iter_holo (Op : (C1Pt → ℂ) → C1Pt → ℂ) (U : Set C1Pt)
    (hhol : ∀ g : C1Pt → ℂ, DifferentiableOn ℂ g U → DifferentiableOn ℂ (Op g) U) :
    ∀ (n : ℕ) (g : C1Pt → ℂ), DifferentiableOn ℂ g U → DifferentiableOn ℂ (Op^[n] g) U := by
  intro n
  induction n with
  | zero => intro g hg; exact hg
  | succ n ih =>
    intro g hg
    rw [Function.iterate_succ_apply]
    exact ih (Op g) (hhol g hg)

theorem S_c_1_iterate_bounds_v1.iter (Op : (C1Pt → ℂ) → C1Pt → ℂ) (K δ : ℝ) (y : C1Pt)
    (hδ : 0 < δ)
    (hhol : ∀ (U : Set C1Pt) (g : C1Pt → ℂ), IsOpen U → DifferentiableOn ℂ g U →
      DifferentiableOn ℂ (Op g) U)
    (hbd : ∀ (g : C1Pt → ℂ) (z : C1Pt) (N : ℝ), DifferentiableOn ℂ g (Metric.ball z δ) →
      (∀ w ∈ Metric.ball z δ, ‖g w‖ ≤ N) → ‖Op g z‖ ≤ N * K) :
    ∀ (n : ℕ) (g : C1Pt → ℂ) (ρ N : ℝ), (n : ℝ) * δ < ρ →
      DifferentiableOn ℂ g (Metric.ball y ρ) → (∀ z ∈ Metric.ball y ρ, ‖g z‖ ≤ N) →
        ‖Op^[n] g y‖ ≤ N * K ^ n := by
  intro n
  induction n with
  | zero =>
    intro g ρ N hρ _ hN
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    exact hN y (Metric.mem_ball_self (by simpa using hρ))
  | succ n ih =>
    intro g ρ N hρ hg hN
    rw [Function.iterate_succ_apply]
    have hρ' : (n : ℝ) * δ < ρ - δ := by
      have h1 : ((n + 1 : ℕ) : ℝ) * δ = n * δ + δ := by push_cast; ring
      linarith
    have h := ih (Op g) (ρ - δ) (N * K) hρ'
      ((hhol _ g Metric.isOpen_ball hg).mono (Metric.ball_subset_ball (by linarith)))
      (fun z hz => hbd g z N (hg.mono (S_c_1_iterate_bounds_v1.sub_ball y z ρ δ hz))
        fun w hw => hN w (S_c_1_iterate_bounds_v1.sub_ball y z ρ δ hz hw))
    calc ‖Op^[n] (Op g) y‖ ≤ N * K * K ^ n := h
      _ = N * K ^ (n + 1) := by ring

theorem S_c_1_iterate_bounds_v1 (h₁ : T_c_1_partial_calculus)
    (h₂ : T_holo_fderiv_cauchy_bound) : T_c_1_iterate_bounds := by
  have hpc := h₁
  unfold T_c_1_partial_calculus at hpc
  have dd : ∀ (U : Set C1Pt) (g : C1Pt → ℂ), IsOpen U → DifferentiableOn ℂ g U →
      ∀ a, DifferentiableOn ℂ (c1D a (c1D a g)) U :=
    fun U g hU hg a => (hpc U _ hU ((hpc U g hU hg).1 a)).1 a
  have hTan : ∀ (U : Set C1Pt) (g : C1Pt → ℂ), IsOpen U → DifferentiableOn ℂ g U →
      DifferentiableOn ℂ (c1LapTan g) U := by
    intro U g hU hg
    show DifferentiableOn ℂ (fun x => c1D 2 (c1D 2 g) x + c1D 3 (c1D 3 g) x) U
    exact (dd U g hU hg 2).fun_add (dd U g hU hg 3)
  have hWave : ∀ (ε : ℂ) (U : Set C1Pt) (g : C1Pt → ℂ), IsOpen U → DifferentiableOn ℂ g U →
      DifferentiableOn ℂ (c1WaveStep ε g) U := by
    intro ε U g hU hg
    show DifferentiableOn ℂ (fun x => -ε * (c1D 1 (c1D 1 g) x + c1LapTan g x)) U
    exact ((dd U g hU hg 1).fun_add (hTan U g hU hg)).const_mul (-ε)
  refine ⟨fun U g hU hg n => ⟨fun a => ?_, fun ε => ?_, ?_⟩, ?_⟩
  · exact S_c_1_iterate_bounds_v1.iter_holo (c1D a) U (fun g hg => (hpc U g hU hg).1 a) n g hg
  · exact S_c_1_iterate_bounds_v1.iter_holo _ U (fun g hg => hWave ε U g hU hg) n g hg
  · exact S_c_1_iterate_bounds_v1.iter_holo _ U (fun g hg => hTan U g hU hg) n g hg
  intro g y ρ δ N n hδ hn hg hN
  refine ⟨fun a => ?_, fun ε hε => ?_, ?_⟩
  · have h := S_c_1_iterate_bounds_v1.iter (c1D a) (1 / δ) δ y hδ
      (fun U g hU hg => (hpc U g hU hg).1 a)
      (fun g z N hg hN => by
        rw [mul_one_div]
        exact S_c_1_iterate_bounds_v1.d1 h₂ g z δ N hδ hg hN a) n g ρ N hn hg hN
    calc ‖(c1D a)^[n] g y‖ ≤ N * (1 / δ) ^ n := h
      _ = N / δ ^ n := by ring
  · refine S_c_1_iterate_bounds_v1.iter (c1WaveStep ε) (12 / δ ^ 2) δ y hδ
      (fun U g hU hg => hWave ε U g hU hg) (fun g z N hg hN => ?_) n g ρ N hn hg hN
    have h1 := S_c_1_iterate_bounds_v1.d2 h₂ h₁ g z δ N hδ hg hN 1
    have h2 := S_c_1_iterate_bounds_v1.d2 h₂ h₁ g z δ N hδ hg hN 2
    have h3 := S_c_1_iterate_bounds_v1.d2 h₂ h₁ g z δ N hδ hg hN 3
    show ‖-ε * (c1D 1 (c1D 1 g) z + (c1D 2 (c1D 2 g) z + c1D 3 (c1D 3 g) z))‖ ≤ _
    rw [norm_mul, norm_neg]
    calc ‖ε‖ * ‖c1D 1 (c1D 1 g) z + (c1D 2 (c1D 2 g) z + c1D 3 (c1D 3 g) z)‖
        ≤ 1 * (N / (δ / 2) / (δ / 2) + (N / (δ / 2) / (δ / 2) + N / (δ / 2) / (δ / 2))) :=
          mul_le_mul hε ((norm_add_le _ _).trans (add_le_add h1
            ((norm_add_le _ _).trans (add_le_add h2 h3)))) (norm_nonneg _) zero_le_one
      _ = N * (12 / δ ^ 2) := by ring
  · refine S_c_1_iterate_bounds_v1.iter c1LapTan (8 / δ ^ 2) δ y hδ
      (fun U g hU hg => hTan U g hU hg) (fun g z N hg hN => ?_) n g ρ N hn hg hN
    have h2 := S_c_1_iterate_bounds_v1.d2 h₂ h₁ g z δ N hδ hg hN 2
    have h3 := S_c_1_iterate_bounds_v1.d2 h₂ h₁ g z δ N hδ hg hN 3
    show ‖c1D 2 (c1D 2 g) z + c1D 3 (c1D 3 g) z‖ ≤ _
    calc ‖c1D 2 (c1D 2 g) z + c1D 3 (c1D 3 g) z‖
        ≤ N / (δ / 2) / (δ / 2) + N / (δ / 2) / (δ / 2) :=
          (norm_add_le _ _).trans (add_le_add h2 h3)
      _ = N * (8 / δ ^ 2) := by ring

end ProjectiveTwistorEinsteinGerms.Cards
