module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_data_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_source_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_wave_series_v1.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_wave_series_v1.D_lin (a : Fin 4) (x : C1Pt) (f g : C1Pt → ℂ) (c : ℂ)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    c1D a (fun y => f y + c * g y) x = c1D a f x + c * c1D a g x := by
  simp only [c1D]
  rw [fderiv_fun_add hf (hg.const_mul c), fderiv_const_mul hg c]
  rfl

theorem S_c_1_wave_series_v1.DD_lin (hpc : T_c_1_partial_calculus) (a : Fin 4)
    (U : Set C1Pt) (hU : IsOpen U) (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (c : ℂ)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    c1D a (c1D a (fun y => f y + c * g y)) x = c1D a (c1D a f) x + c * c1D a (c1D a g) x := by
  have hpc' := hpc
  unfold T_c_1_partial_calculus at hpc'
  rw [S_c_1_wave_series_v1.D_congr a U hU x hx _ (fun y => c1D a f y + c * c1D a g y)
    fun y hy => S_c_1_wave_series_v1.D_lin a y f g c (hf.differentiableAt (hU.mem_nhds hy))
      (hg.differentiableAt (hU.mem_nhds hy))]
  exact S_c_1_wave_series_v1.D_lin a x _ _ c
    (((hpc' U f hU hf).1 a).differentiableAt (hU.mem_nhds hx))
    (((hpc' U g hU hg).1 a).differentiableAt (hU.mem_nhds hx))

theorem S_c_1_wave_series_v1.box_lin (hpc : T_c_1_partial_calculus) (ε : ℂ)
    (U : Set C1Pt) (hU : IsOpen U) (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (c : ℂ)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    c1Box ε (fun y => f y + c * g y) x = c1Box ε f x + c * c1Box ε g x := by
  show ∑ a, c1EtaInv ε a * c1D a (c1D a (fun y => f y + c * g y)) x =
    ∑ a, c1EtaInv ε a * c1D a (c1D a f) x + c * ∑ a, c1EtaInv ε a * c1D a (c1D a g) x
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [S_c_1_wave_series_v1.DD_lin hpc a U hU x hx f g c hf hg]
  ring

theorem S_c_1_wave_series_v1.iterD (a : Fin 4) (V : Set C1Pt) (hV : IsOpen V) :
    ∀ (n : ℕ) (f g : C1Pt → ℂ), (∀ y ∈ V, f y = g y) →
      ∀ y ∈ V, (c1D a)^[n] f y = (c1D a)^[n] g y := by
  intro n
  induction n with
  | zero => intro f g h; exact h
  | succ n ih =>
    intro f g h
    simp only [Function.iterate_succ_apply]
    exact ih _ _ fun y hy => S_c_1_wave_series_v1.D_congr a V hV y hy f g h

theorem S_c_1_wave_series_v1.iterW (ε : ℂ) (V : Set C1Pt) (hV : IsOpen V) :
    ∀ (n : ℕ) (f g : C1Pt → ℂ), (∀ y ∈ V, f y = g y) →
      ∀ y ∈ V, (c1WaveStep ε)^[n] f y = (c1WaveStep ε)^[n] g y := by
  intro n
  induction n with
  | zero => intro f g h; exact h
  | succ n ih =>
    intro f g h
    simp only [Function.iterate_succ_apply]
    refine ih _ _ fun y hy => ?_
    have hD : ∀ i : Fin 4, c1D i (c1D i f) y = c1D i (c1D i g) y := fun i =>
      S_c_1_wave_series_v1.D_congr i V hV y hy _ _ fun z hz =>
        S_c_1_wave_series_v1.D_congr i V hV z hz f g h
    show -ε * (c1D 1 (c1D 1 f) y + (c1D 2 (c1D 2 f) y + c1D 3 (c1D 3 f) y)) =
      -ε * (c1D 1 (c1D 1 g) y + (c1D 2 (c1D 2 g) y + c1D 3 (c1D 3 g) y))
    rw [hD 1, hD 2, hD 3]

theorem S_c_1_wave_series_v1.P_norm (y : C1Pt) : ‖c1AtTime 0 y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => ?_
  by_cases hj : j = 0
  · subst hj
    simp [c1AtTime]
  · simp only [c1AtTime, Function.update_of_ne hj]
    exact norm_le_pi_norm y j

theorem S_c_1_wave_series_v1.symA (ε : ℂ) (T : C1Field) (a b : Fin 4) :
    c1Comp (c1DataA ε T) a b = c1Comp (c1DataA ε T) b a := by
  funext y
  simp only [c1Comp, c1DataA]
  by_cases h : a = b
  · subst h
    rfl
  · simp [h, Ne.symm h]

theorem S_c_1_wave_series_v1.symB (ε : ℂ) (T : C1Field) (a b : Fin 4) :
    c1Comp (c1DataB ε T) a b = c1Comp (c1DataB ε T) b a := by
  funext y
  fin_cases a <;> fin_cases b <;> simp [c1Comp, c1DataB]

theorem S_c_1_wave_series_v1 (h₁ : T_c_1_wave_data_series) (h₂ : T_c_1_wave_source_series)
    (h₃ : T_c_1_partial_calculus) : T_c_1_wave_series := by
  have hds := h₁
  unfold T_c_1_wave_data_series at hds
  have hss := h₂
  unfold T_c_1_wave_source_series at hss
  unfold T_c_1_wave_series
  intro ε hε
  refine ⟨1 / 256, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro R M N₁ N₂ T hR hT hTs hA hB hTM hAN hBN
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hρ : (1 : ℝ) / 256 * R = R / 256 := by ring
  rw [hρ]
  have hU : IsOpen (c1Polydisc (R / 256)) := Metric.isOpen_ball
  have hUR : c1Polydisc (R / 256) ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  have hcomp : ∀ (F : C1Field), DifferentiableOn ℂ F (c1Polydisc R) → ∀ a b,
      DifferentiableOn ℂ (c1Comp F a b) (c1Polydisc R) := fun F hF a b =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hF a) b
  have hcn : ∀ (F : C1Field) (N : ℝ), (∀ x ∈ c1Polydisc R, ‖F x‖ ≤ N) → ∀ a b,
      ∀ x ∈ c1Polydisc R, ‖c1Comp F a b x‖ ≤ N := fun F N hF a b x hx =>
    ((norm_le_pi_norm (F x a) b).trans (norm_le_pi_norm (F x) a)).trans (hF x hx)
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Fin 4 → C1Pt → ℂ, ∀ a b, S a b = fun x => ∑' j : ℕ,
      ((x 0) ^ (2 * j) / ((2 * j).factorial : ℂ) *
          ((c1WaveStep ε)^[j] (c1Comp (c1DataA ε T) a b)) (c1AtTime 0 x)
        + (x 0) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
          ((c1WaveStep ε)^[j] (c1Comp (c1DataB ε T) a b)) (c1AtTime 0 x)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 4 → Fin 4 → C1Pt → ℂ, ∀ a b, Q a b = fun x => ∑' p : ℕ × ℕ,
      (x 0) ^ (p.1 + 2 * p.2 + 2) / ((p.1 + 2 * p.2 + 2).factorial : ℂ) *
        ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] (c1Comp T a b)))) (c1AtTime 0 x) :=
    ⟨_, fun _ _ => rfl⟩
  have hH : ∀ a b x, c1HBar ε T x a b = S a b x + -2 * ε * Q a b x := by
    intro a b x
    rw [hS a b, hQ a b]
    rfl
  have hHc : ∀ a b, c1Comp (c1HBar ε T) a b = fun x => S a b x + -2 * ε * Q a b x :=
    fun a b => funext fun x => hH a b x
  have HD := fun a b => hds ε hε R N₁ N₂ (c1Comp (c1DataA ε T) a b)
    (c1Comp (c1DataB ε T) a b) hR (hcomp _ hA a b) (hcomp _ hB a b) (hcn _ _ hAN a b)
    (hcn _ _ hBN a b) (S a b) (hS a b)
  have HS := fun a b => hss ε hε R M (c1Comp T a b) hR (hcomp _ hT a b) (hcn _ _ hTM a b)
    (Q a b) (hQ a b)
  -- symmetry of the source series
  have hQsym : ∀ a b, ∀ x ∈ c1Polydisc (R / 256), Q a b x = Q b a x := by
    intro a b x hx
    have hT' : ∀ y ∈ c1Polydisc R, c1Comp T a b y = c1Comp T b a y := fun y hy => hTs y hy a b
    have hP : c1AtTime 0 x ∈ c1Polydisc R :=
      hUR (mem_ball_zero_iff.mpr ((S_c_1_wave_series_v1.P_norm x).trans_lt
        (mem_ball_zero_iff.mp hx)))
    rw [hQ a b, hQ b a]
    refine tsum_congr fun p => ?_
    congr 1
    refine S_c_1_wave_series_v1.iterW ε _ Metric.isOpen_ball p.2 _ _ (fun y hy => ?_) _ hP
    have hPy : c1AtTime 0 y ∈ c1Polydisc R := mem_ball_zero_iff.mpr
      ((S_c_1_wave_series_v1.P_norm y).trans_lt (mem_ball_zero_iff.mp hy))
    exact S_c_1_wave_series_v1.iterD 0 _ Metric.isOpen_ball p.1 _ _ hT' _ hPy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_
    exact ((HD a b).1.fun_add ((HS a b).1.const_mul (-2 * ε))).congr fun x _ => hH a b x
  · intro x hx a b
    rw [hH a b x, hH b a x, hQsym a b x hx, hS a b, hS b a, S_c_1_wave_series_v1.symA ε T a b,
      S_c_1_wave_series_v1.symB ε T a b]
  · intro x hx a b
    rw [hHc a b, S_c_1_wave_series_v1.box_lin h₃ ε _ hU x hx (S a b) (Q a b) (-2 * ε)
      (HD a b).1 (HS a b).1, ((HD a b).2 x hx).1, ((HS a b).2 x hx).1]
    show 0 + -2 * ε * (ε⁻¹ * T x a b) = -2 * T x a b
    linear_combination (-2 * T x a b) * mul_inv_cancel₀ hε0
  · intro x hx
    have hN : 0 ≤ 2 * (N₁ + R * N₂ + R ^ 2 * M) := by
      have h1 := (norm_nonneg _).trans (hAN 0 (Metric.mem_ball_self hR))
      have h2 := (norm_nonneg _).trans (hBN 0 (Metric.mem_ball_self hR))
      have h3 := (norm_nonneg _).trans (hTM 0 (Metric.mem_ball_self hR))
      have h4 := mul_nonneg hR.le h2
      have h5 := mul_nonneg (sq_nonneg R) h3
      linarith
    refine (pi_norm_le_iff_of_nonneg hN).2 fun a => (pi_norm_le_iff_of_nonneg hN).2 fun b => ?_
    rw [hH a b x]
    have hSn := ((HD a b).2 x hx).2.1
    have hQn := ((HS a b).2 x hx).2.1
    calc ‖S a b x + -2 * ε * Q a b x‖ ≤ ‖S a b x‖ + ‖-2 * ε * Q a b x‖ := norm_add_le _ _
      _ = ‖S a b x‖ + 2 * ‖Q a b x‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_two, hεn, mul_one]
      _ ≤ 2 * (N₁ + R * N₂) + 2 * (R ^ 2 * M) := by linarith
      _ = 2 * (N₁ + R * N₂ + R ^ 2 * M) := by ring
  · intro x hx hx0
    refine ⟨funext fun a => funext fun b => ?_, fun a b => ?_⟩
    · rw [hH a b x, (((HD a b).2 x hx).2.2 hx0).1, (((HS a b).2 x hx).2.2 hx0).1]
      simp [c1Comp]
    · rw [hHc a b, S_c_1_wave_series_v1.D_lin 0 x (S a b) (Q a b) (-2 * ε)
        ((HD a b).1.differentiableAt (hU.mem_nhds hx))
        ((HS a b).1.differentiableAt (hU.mem_nhds hx)),
        (((HD a b).2 x hx).2.2 hx0).2, (((HS a b).2 x hx).2.2 hx0).2]
      simp [c1Comp]

end ProjectiveTwistorEinsteinGerms.Cards
