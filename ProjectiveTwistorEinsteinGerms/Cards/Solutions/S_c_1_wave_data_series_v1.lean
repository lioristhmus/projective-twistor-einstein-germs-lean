module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_data_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_time_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_term_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_iterate_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_wave_data_series_v1.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_wave_data_series_v1.D_add (a : Fin 4) (x : C1Pt) (f g : C1Pt → ℂ)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    c1D a (fun y => f y + g y) x = c1D a f x + c1D a g x := by
  simp only [c1D]
  rw [fderiv_fun_add hf hg]
  rfl

theorem S_c_1_wave_data_series_v1.DD_congr (a b : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D b (c1D a f) x = c1D b (c1D a g) x :=
  S_c_1_wave_data_series_v1.D_congr b U hU x hx _ _ fun y hy =>
    S_c_1_wave_data_series_v1.D_congr a U hU y hy f g h

theorem S_c_1_wave_data_series_v1.DD_add (hpc : T_c_1_partial_calculus) (a : Fin 4)
    (U : Set C1Pt) (hU : IsOpen U) (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    c1D a (c1D a (fun y => f y + g y)) x = c1D a (c1D a f) x + c1D a (c1D a g) x := by
  have hpc' := hpc
  unfold T_c_1_partial_calculus at hpc'
  rw [S_c_1_wave_data_series_v1.D_congr a U hU x hx _ (fun y => c1D a f y + c1D a g y)
    fun y hy => S_c_1_wave_data_series_v1.D_add a y f g (hf.differentiableAt (hU.mem_nhds hy))
      (hg.differentiableAt (hU.mem_nhds hy))]
  exact S_c_1_wave_data_series_v1.D_add a x _ _
    (((hpc' U f hU hf).1 a).differentiableAt (hU.mem_nhds hx))
    (((hpc' U g hU hg).1 a).differentiableAt (hU.mem_nhds hx))

theorem S_c_1_wave_data_series_v1.box_eq (ε : ℂ) (f : C1Pt → ℂ) (x : C1Pt) :
    c1Box ε f x = ε⁻¹ * c1D 0 (c1D 0 f) x +
      (c1D 1 (c1D 1 f) x + (c1D 2 (c1D 2 f) x + c1D 3 (c1D 3 f) x)) := by
  show ∑ a, c1EtaInv ε a * c1D a (c1D a f) x = _
  rw [Fin.sum_univ_four]
  have h0 : c1EtaInv ε 0 = ε⁻¹ := rfl
  have h1 : c1EtaInv ε 1 = 1 := rfl
  have h2 : c1EtaInv ε 2 = 1 := rfl
  have h3 : c1EtaInv ε 3 = 1 := rfl
  rw [h0, h1, h2, h3]
  ring

theorem S_c_1_wave_data_series_v1.box_add (hpc : T_c_1_partial_calculus) (ε : ℂ)
    (U : Set C1Pt) (hU : IsOpen U) (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    c1Box ε (fun y => f y + g y) x = c1Box ε f x + c1Box ε g x := by
  rw [S_c_1_wave_data_series_v1.box_eq ε (fun y => f y + g y) x,
    S_c_1_wave_data_series_v1.box_eq ε f x, S_c_1_wave_data_series_v1.box_eq ε g x]
  rw [S_c_1_wave_data_series_v1.DD_add hpc 0 U hU x hx f g hf hg,
    S_c_1_wave_data_series_v1.DD_add hpc 1 U hU x hx f g hf hg,
    S_c_1_wave_data_series_v1.DD_add hpc 2 U hU x hx f g hf hg,
    S_c_1_wave_data_series_v1.DD_add hpc 3 U hU x hx f g hf hg]
  ring

theorem S_c_1_wave_data_series_v1.box_congr (ε : ℂ) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1Box ε f x = c1Box ε g x := by
  rw [S_c_1_wave_data_series_v1.box_eq ε f x, S_c_1_wave_data_series_v1.box_eq ε g x]
  rw [S_c_1_wave_data_series_v1.DD_congr 0 0 U hU x hx f g h,
    S_c_1_wave_data_series_v1.DD_congr 1 1 U hU x hx f g h,
    S_c_1_wave_data_series_v1.DD_congr 2 2 U hU x hx f g h,
    S_c_1_wave_data_series_v1.DD_congr 3 3 U hU x hx f g h]

theorem S_c_1_wave_data_series_v1.fac_step (m n : ℕ) (hn : n = m + 2) :
    ((n.factorial : ℂ))⁻¹ * (n : ℂ) * ((n - 1 : ℕ) : ℂ) = ((m.factorial : ℂ))⁻¹ := by
  subst hn
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : (m + 2).factorial = (m + 2) * ((m + 1) * m.factorial) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
  rw [h1, h2]
  have hA : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
  calc ((m + 2 : ℕ) : ℂ)⁻¹ * (((m + 1 : ℕ) : ℂ)⁻¹ * ((m.factorial : ℕ) : ℂ)⁻¹) *
        ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)
      = (((m + 2 : ℕ) : ℂ)⁻¹ * ((m + 2 : ℕ) : ℂ)) * (((m + 1 : ℕ) : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ)) *
          ((m.factorial : ℕ) : ℂ)⁻¹ := by ring
    _ = ((m.factorial : ℕ) : ℂ)⁻¹ := by
        rw [inv_mul_cancel₀ hA, inv_mul_cancel₀ hB, one_mul, one_mul]

theorem S_c_1_wave_data_series_v1.tele (ε : ℂ) (d s : ℕ → ℂ) (D Sx : ℂ) (hd : HasSum d D)
    (hs : HasSum s Sx) (h0 : d 0 = 0) (hstep : ∀ j, ε⁻¹ * d (j + 1) = -s j) :
    ε⁻¹ * D + Sx = 0 := by
  have h1 : HasSum (fun j => d (j + 1)) D := by
    have h := (hasSum_nat_add_iff' 1).mpr hd
    simpa [h0] using h
  have h2 : HasSum (fun j => ε⁻¹ * d (j + 1)) (ε⁻¹ * D) := h1.mul_left ε⁻¹
  simp only [hstep] at h2
  rw [h2.unique hs.neg]
  ring

theorem S_c_1_wave_data_series_v1.normt (n m : ℕ) (z w : ℂ) :
    ‖((n.factorial : ℂ))⁻¹ * z ^ m * w‖ = ‖z‖ ^ m * ‖w‖ / (n.factorial : ℝ) := by
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  ring

/-- One time-monomial family `∑_j (x^0)^{k_j}/k_j! · W^j g (0, x')` with `k_{j+1} = k_j + 2`. -/
theorem S_c_1_wave_data_series_v1.fam (hts : T_c_1_time_series)
    (ε : ℂ) (hε0 : ε ≠ 0) (ρ : ℝ) (k : ℕ → ℕ) (hk0 : k 0 ≤ 1) (hk : ∀ j, k (j + 1) = k j + 2)
    (g : C1Pt → ℂ) (hg : ∀ j : ℕ, DifferentiableOn ℂ ((c1WaveStep ε)^[j] g) (c1Polydisc ρ))
    (u : ℕ → ℝ) (hu : Summable u)
    (hb : ∀ j : ℕ, ∀ x ∈ c1Polydisc ρ, ‖((k j).factorial : ℂ)⁻¹ * x 0 ^ k j *
      (c1WaveStep ε)^[j] g (c1AtTime 0 x)‖ ≤ u j)
    (F : C1Pt → ℂ) (hF : F = fun x => ∑' j : ℕ, ((k j).factorial : ℂ)⁻¹ * x 0 ^ k j *
      (c1WaveStep ε)^[j] g (c1AtTime 0 x)) :
    DifferentiableOn ℂ F (c1Polydisc ρ) ∧
    ∀ x ∈ c1Polydisc ρ,
      HasSum (fun j : ℕ => ((k j).factorial : ℂ)⁻¹ * x 0 ^ k j *
        (c1WaveStep ε)^[j] g (c1AtTime 0 x)) (F x) ∧
      HasSum (fun j : ℕ => ((k j).factorial : ℂ)⁻¹ * ((k j : ℕ) : ℂ) *
        x 0 ^ (k j - 1) * (c1WaveStep ε)^[j] g (c1AtTime 0 x)) (c1D 0 F x) ∧
      c1Box ε F x = 0 := by
  have hts' := hts
  unfold T_c_1_time_series at hts'
  subst hF
  obtain ⟨hdiff, hall⟩ := hts' ℕ ρ (fun j => ((k j).factorial : ℂ)⁻¹) k
    (fun j => (c1WaveStep ε)^[j] g) u hg hu hb
  refine ⟨hdiff, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hall x hx
  refine ⟨h0, h1, ?_⟩
  rw [S_c_1_wave_data_series_v1.box_eq]
  have hd : HasSum (fun j : ℕ => ((k j).factorial : ℂ)⁻¹ * ((k j : ℕ) : ℂ) *
      ((k j - 1 : ℕ) : ℂ) * x 0 ^ (k j - 1 - 1) * (c1WaveStep ε)^[j] g (c1AtTime 0 x))
      (c1D 0 (c1D 0 (fun y => ∑' j : ℕ, ((k j).factorial : ℂ)⁻¹ * y 0 ^ k j *
        (c1WaveStep ε)^[j] g (c1AtTime 0 y))) x) := h2
  have hs : ∀ a : Fin 4, a ≠ 0 → HasSum (fun j : ℕ => ((k j).factorial : ℂ)⁻¹ * x 0 ^ k j *
      c1D a (c1D a ((c1WaveStep ε)^[j] g)) (c1AtTime 0 x))
      (c1D a (c1D a (fun y => ∑' j : ℕ, ((k j).factorial : ℂ)⁻¹ * y 0 ^ k j *
        (c1WaveStep ε)^[j] g (c1AtTime 0 y))) x) := h3
  refine S_c_1_wave_data_series_v1.tele ε _ _ _ _ hd
    ((hs 1 (by decide)).add ((hs 2 (by decide)).add (hs 3 (by decide)))) ?_ ?_
  · rcases (show k 0 = 0 ∨ k 0 = 1 by omega) with h | h <;> simp [h]
  · intro j
    have e3 : (c1WaveStep ε)^[j + 1] g (c1AtTime 0 x) =
        -ε * (c1D 1 (c1D 1 ((c1WaveStep ε)^[j] g)) (c1AtTime 0 x) +
          (c1D 2 (c1D 2 ((c1WaveStep ε)^[j] g)) (c1AtTime 0 x) +
            c1D 3 (c1D 3 ((c1WaveStep ε)^[j] g)) (c1AtTime 0 x))) := by
      rw [Function.iterate_succ_apply']
      rfl
    have e2 : k (j + 1) - 1 - 1 = k j := by rw [hk j]; omega
    rw [S_c_1_wave_data_series_v1.fac_step (k j) (k (j + 1)) (hk j), e2, e3]
    linear_combination (-(((k j).factorial : ℂ))⁻¹ * x 0 ^ k j *
      (c1D 1 (c1D 1 ((c1WaveStep ε)^[j] g)) (c1AtTime 0 x) +
        (c1D 2 (c1D 2 ((c1WaveStep ε)^[j] g)) (c1AtTime 0 x) +
          c1D 3 (c1D 3 ((c1WaveStep ε)^[j] g)) (c1AtTime 0 x)))) * inv_mul_cancel₀ hε0

theorem S_c_1_wave_data_series_v1 (h₁ : T_c_1_time_series) (h₂ : T_c_1_wave_term_bounds)
    (h₃ : T_c_1_iterate_bounds) (h₄ : T_c_1_partial_calculus) : T_c_1_wave_data_series := by
  have hwtb := h₂
  unfold T_c_1_wave_term_bounds at hwtb
  have hib := h₃
  unfold T_c_1_iterate_bounds at hib
  unfold T_c_1_wave_data_series
  intro ε hε R N₁ N₂ gA gB hR hA hB hNA hNB S hS
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε1 : ‖ε‖ ≤ 1 := by rcases hε with rfl | rfl <;> simp
  have hN2 : 0 ≤ N₂ := (norm_nonneg _).trans (hNB 0 (Metric.mem_ball_self hR))
  have hN1 : 0 ≤ N₁ := (norm_nonneg _).trans (hNA 0 (Metric.mem_ball_self hR))
  have hρ0 : 0 < R / 256 := by linarith
  have hU : IsOpen (c1Polydisc (R / 256)) := Metric.isOpen_ball
  have hUR : c1Polydisc (R / 256) ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  have hgA : ∀ j, DifferentiableOn ℂ ((c1WaveStep ε)^[j] gA) (c1Polydisc (R / 256)) := fun j =>
    ((hib.1 _ gA Metric.isOpen_ball hA j).2.1 ε).mono hUR
  have hgB : ∀ j, DifferentiableOn ℂ ((c1WaveStep ε)^[j] gB) (c1Polydisc (R / 256)) := fun j =>
    ((hib.1 _ gB Metric.isOpen_ball hB j).2.1 ε).mono hUR
  have hx0le : ∀ x ∈ c1Polydisc (R / 256), ‖x 0‖ ≤ R / 256 := fun x hx =>
    ((norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)).le
  have hbA : ∀ j : ℕ, ∀ x ∈ c1Polydisc (R / 256), ‖((2 * j).factorial : ℂ)⁻¹ * x 0 ^ (2 * j) *
      (c1WaveStep ε)^[j] gA (c1AtTime 0 x)‖ ≤ N₁ * (1 / 16) ^ j := by
    intro j x hx
    have hf : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [S_c_1_wave_data_series_v1.normt, div_le_iff₀ hf]
    exact (hwtb ε hε1 R N₁ gA hR hA hNA j 0 x hx).1.trans (le_of_eq (by ring))
  have hbB : ∀ j : ℕ, ∀ x ∈ c1Polydisc (R / 256), ‖((2 * j + 1).factorial : ℂ)⁻¹ *
      x 0 ^ (2 * j + 1) * (c1WaveStep ε)^[j] gB (c1AtTime 0 x)‖ ≤
        R / 256 * N₂ * (1 / 16) ^ j := by
    intro j x hx
    have hf : (0 : ℝ) < ((2 * j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hff : ((2 * j).factorial : ℝ) ≤ ((2 * j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [S_c_1_wave_data_series_v1.normt, div_le_iff₀ hf]
    have h := (hwtb ε hε1 R N₂ gB hR hB hNB j 0 x hx).1
    calc ‖x 0‖ ^ (2 * j + 1) * ‖(c1WaveStep ε)^[j] gB (c1AtTime 0 x)‖
        = ‖x 0‖ * (‖x 0‖ ^ (2 * j) * ‖(c1WaveStep ε)^[j] gB (c1AtTime 0 x)‖) := by ring
      _ ≤ R / 256 * (N₂ * ((2 * j).factorial : ℝ) * (1 / 16) ^ j) :=
          mul_le_mul (hx0le x hx) h (by positivity) hρ0.le
      _ ≤ R / 256 * (N₂ * ((2 * j + 1).factorial : ℝ) * (1 / 16) ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hff hN2) (by positivity)) hρ0.le
      _ = R / 256 * N₂ * (1 / 16) ^ j * ((2 * j + 1).factorial : ℝ) := by ring
  have hgeo : HasSum (fun j : ℕ => ((1 : ℝ) / 16) ^ j) (1 - 1 / 16)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨FA, hFA⟩ : ∃ F : C1Pt → ℂ, F = fun x => ∑' j : ℕ, ((2 * j).factorial : ℂ)⁻¹ *
      x 0 ^ (2 * j) * (c1WaveStep ε)^[j] gA (c1AtTime 0 x) := ⟨_, rfl⟩
  obtain ⟨FB, hFB⟩ : ∃ F : C1Pt → ℂ, F = fun x => ∑' j : ℕ, ((2 * j + 1).factorial : ℂ)⁻¹ *
      x 0 ^ (2 * j + 1) * (c1WaveStep ε)^[j] gB (c1AtTime 0 x) := ⟨_, rfl⟩
  obtain ⟨dA, hA'⟩ := S_c_1_wave_data_series_v1.fam h₁ ε hε0 (R / 256) (fun j => 2 * j)
    (by norm_num) (fun j => by show 2 * (j + 1) = 2 * j + 2; ring) gA hgA _
    (hgeo.summable.mul_left N₁) hbA FA hFA
  obtain ⟨dB, hB'⟩ := S_c_1_wave_data_series_v1.fam h₁ ε hε0 (R / 256) (fun j => 2 * j + 1)
    (by norm_num) (fun j => by show 2 * (j + 1) + 1 = 2 * j + 1 + 2; ring) gB hgB _
    (hgeo.summable.mul_left (R / 256 * N₂)) hbB FB hFB
  have hSx : ∀ x ∈ c1Polydisc (R / 256), S x = FA x + FB x := by
    intro x hx
    have h1 : HasSum (fun j : ℕ => ((2 * j).factorial : ℂ)⁻¹ * x 0 ^ (2 * j) *
        (c1WaveStep ε)^[j] gA (c1AtTime 0 x)) (FA x) := (hA' x hx).1
    have h2 : HasSum (fun j : ℕ => ((2 * j + 1).factorial : ℂ)⁻¹ * x 0 ^ (2 * j + 1) *
        (c1WaveStep ε)^[j] gB (c1AtTime 0 x)) (FB x) := (hB' x hx).1
    have h3 : HasSum (fun j : ℕ =>
        (x 0) ^ (2 * j) / ((2 * j).factorial : ℂ) * ((c1WaveStep ε)^[j] gA) (c1AtTime 0 x)
          + (x 0) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
            ((c1WaveStep ε)^[j] gB) (c1AtTime 0 x)) (FA x + FB x) := by
      have e : (fun j : ℕ =>
          (x 0) ^ (2 * j) / ((2 * j).factorial : ℂ) * ((c1WaveStep ε)^[j] gA) (c1AtTime 0 x)
            + (x 0) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
              ((c1WaveStep ε)^[j] gB) (c1AtTime 0 x)) = fun j : ℕ =>
          ((2 * j).factorial : ℂ)⁻¹ * x 0 ^ (2 * j) * (c1WaveStep ε)^[j] gA (c1AtTime 0 x) +
            ((2 * j + 1).factorial : ℂ)⁻¹ * x 0 ^ (2 * j + 1) *
              (c1WaveStep ε)^[j] gB (c1AtTime 0 x) := by
        funext j
        ring
      rw [e]
      exact h1.add h2
    rw [hS]
    exact h3.tsum_eq
  refine ⟨(dA.fun_add dB).congr hSx, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [S_c_1_wave_data_series_v1.box_congr ε _ hU x hx S (fun y => FA y + FB y) hSx,
      S_c_1_wave_data_series_v1.box_add h₄ ε _ hU x hx FA FB dA dB]
    simp [(hA' x hx).2.2, (hB' x hx).2.2]
  · have nA : ‖FA x‖ ≤ N₁ * (1 - 1 / 16)⁻¹ :=
      (hA' x hx).1.norm_le_of_bounded (hgeo.mul_left N₁) (fun j => hbA j x hx)
    have nB : ‖FB x‖ ≤ R / 256 * N₂ * (1 - 1 / 16)⁻¹ :=
      (hB' x hx).1.norm_le_of_bounded (hgeo.mul_left (R / 256 * N₂)) (fun j => hbB j x hx)
    have h16 : (1 - (1 : ℝ) / 16)⁻¹ = 16 / 15 := by norm_num
    rw [h16] at nA nB
    rw [hSx x hx]
    calc ‖FA x + FB x‖ ≤ ‖FA x‖ + ‖FB x‖ := norm_add_le _ _
      _ ≤ N₁ * (16 / 15) + R / 256 * N₂ * (16 / 15) := add_le_add nA nB
      _ ≤ 2 * (N₁ + R * N₂) := by nlinarith [mul_nonneg hR.le hN2]
  · intro hx0
    have hPx : c1AtTime 0 x = x := by
      show Function.update x 0 0 = x
      rw [← hx0]
      exact Function.update_eq_self 0 x
    have hzA : ∀ j : ℕ, j ≠ 0 → ((2 * j).factorial : ℂ)⁻¹ * x 0 ^ (2 * j) *
        (c1WaveStep ε)^[j] gA (c1AtTime 0 x) = 0 := fun j hj => by
      rw [hx0, zero_pow (by omega), mul_zero, zero_mul]
    have tA : HasSum (fun j : ℕ => ((2 * j).factorial : ℂ)⁻¹ * x 0 ^ (2 * j) *
        (c1WaveStep ε)^[j] gA (c1AtTime 0 x)) (gA x) := by
      convert hasSum_single 0 hzA using 1
      simp [hPx]
    have eA : FA x = gA x := (hA' x hx).1.unique tA
    have hzB : ∀ j : ℕ, ((2 * j + 1).factorial : ℂ)⁻¹ * x 0 ^ (2 * j + 1) *
        (c1WaveStep ε)^[j] gB (c1AtTime 0 x) = 0 := fun j => by
      rw [hx0, zero_pow (by omega), mul_zero, zero_mul]
    have eB : FB x = 0 := (hB' x hx).1.unique (by simp only [hzB]; exact hasSum_zero)
    have hzA' : ∀ j : ℕ, ((2 * j).factorial : ℂ)⁻¹ * ((2 * j : ℕ) : ℂ) * x 0 ^ (2 * j - 1) *
        (c1WaveStep ε)^[j] gA (c1AtTime 0 x) = 0 := by
      intro j
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        simp
      · rw [hx0, zero_pow (by omega), mul_zero, zero_mul]
    have dA0 : c1D 0 FA x = 0 := (hA' x hx).2.1.unique (by simp only [hzA']; exact hasSum_zero)
    have hzB' : ∀ j : ℕ, j ≠ 0 → ((2 * j + 1).factorial : ℂ)⁻¹ * ((2 * j + 1 : ℕ) : ℂ) *
        x 0 ^ (2 * j + 1 - 1) * (c1WaveStep ε)^[j] gB (c1AtTime 0 x) = 0 := fun j hj => by
      rw [hx0, zero_pow (by omega), mul_zero, zero_mul]
    have tB : HasSum (fun j : ℕ => ((2 * j + 1).factorial : ℂ)⁻¹ * ((2 * j + 1 : ℕ) : ℂ) *
        x 0 ^ (2 * j + 1 - 1) * (c1WaveStep ε)^[j] gB (c1AtTime 0 x)) (gB x) := by
      convert hasSum_single 0 hzB' using 1
      simp [hPx]
    have dB0 : c1D 0 FB x = gB x := (hB' x hx).2.1.unique tB
    refine ⟨by rw [hSx x hx, eA, eB, add_zero], ?_⟩
    rw [S_c_1_wave_data_series_v1.D_congr 0 _ hU x hx S (fun y => FA y + FB y) hSx,
      S_c_1_wave_data_series_v1.D_add 0 x FA FB (dA.differentiableAt (hU.mem_nhds hx))
        (dB.differentiableAt (hU.mem_nhds hx)), dA0, dB0, zero_add]

end ProjectiveTwistorEinsteinGerms.Cards
