module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_family_hbar
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_family_ops
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_term_bounds
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_family_hbar_v1.sect {k : ℕ} {U : Set (Fin k → ℂ)} {ρ : ℝ}
    {g : (Fin k → ℂ) → C1Pt → ℂ}
    (hg : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (U ×ˢ c1Polydisc ρ))
    (p : Fin k → ℂ) (hp : p ∈ U) : DifferentiableOn ℂ (g p) (c1Polydisc ρ) :=
  hg.comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
    fun _ hx => ⟨hp, hx⟩

theorem S_c_1_family_hbar_v1.normt (n m : ℕ) (z w : ℂ) :
    ‖z ^ m / (n.factorial : ℂ) * w‖ = ‖z‖ ^ m * ‖w‖ / (n.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  ring

theorem S_c_1_family_hbar_v1.dbound (N r : ℝ) (z w : ℂ) (j : ℕ) (hz : ‖z‖ ≤ r)
    (h : ‖z‖ ^ (2 * j) * ‖w‖ ≤ N * ((2 * j).factorial : ℝ) * (1 / 16) ^ j) :
    ‖z ^ (2 * j) / ((2 * j).factorial : ℂ) * w‖ ≤ N * (1 / 16) ^ j ∧
    ‖z ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) * w‖ ≤ r * (N * (1 / 16) ^ j) := by
  have hf1 : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf2 : ((2 * j).factorial : ℝ) ≤ ((2 * j + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hX0 : 0 ≤ ‖z‖ ^ (2 * j) * ‖w‖ := by positivity
  have hN : 0 ≤ N * (1 / 16) ^ j := by
    have h1 : (0 : ℝ) * ((2 * j).factorial : ℝ) ≤ N * (1 / 16) ^ j * ((2 * j).factorial : ℝ) := by
      rw [zero_mul]
      calc (0 : ℝ) ≤ ‖z‖ ^ (2 * j) * ‖w‖ := hX0
        _ ≤ N * ((2 * j).factorial : ℝ) * (1 / 16) ^ j := h
        _ = N * (1 / 16) ^ j * ((2 * j).factorial : ℝ) := by ring
    exact le_of_mul_le_mul_right h1 hf1
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  refine ⟨?_, ?_⟩
  · rw [S_c_1_family_hbar_v1.normt, div_le_iff₀ hf1]
    calc ‖z‖ ^ (2 * j) * ‖w‖ ≤ N * ((2 * j).factorial : ℝ) * (1 / 16) ^ j := h
      _ = N * (1 / 16) ^ j * ((2 * j).factorial : ℝ) := by ring
  · rw [S_c_1_family_hbar_v1.normt, div_le_iff₀ (hf1.trans_le hf2)]
    calc ‖z‖ ^ (2 * j + 1) * ‖w‖ = ‖z‖ * (‖z‖ ^ (2 * j) * ‖w‖) := by ring
      _ ≤ r * (N * ((2 * j).factorial : ℝ) * (1 / 16) ^ j) := mul_le_mul hz h hX0 hr
      _ = r * (N * (1 / 16) ^ j) * ((2 * j).factorial : ℝ) := by ring
      _ ≤ r * (N * (1 / 16) ^ j) * ((2 * j + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hf2 (mul_nonneg hr hN)

theorem S_c_1_family_hbar_v1.sbound (M r : ℝ) (hM0 : 0 ≤ M) (z w : ℂ) (l j : ℕ) (hz : ‖z‖ ≤ r)
    (h : ‖z‖ ^ (l + 2 * j) * ‖w‖ ≤
      M * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) * (1 / 4) ^ l * (1 / 4) ^ j) :
    ‖z ^ (l + 2 * j + 2) / ((l + 2 * j + 2).factorial : ℂ) * w‖ ≤
      r ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) := by
  have hf : (0 : ℝ) < ((l + 2 * j + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hff : (l.factorial : ℝ) * ((2 * j).factorial : ℝ) ≤ ((l + 2 * j + 2).factorial : ℝ) := by
    have h1 : l.factorial * (2 * j).factorial ≤ (l + 2 * j).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add l (2 * j))
    have h2 : (l + 2 * j).factorial ≤ (l + 2 * j + 2).factorial := Nat.factorial_le (by omega)
    exact_mod_cast h1.trans h2
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hq : (0 : ℝ) ≤ r ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) := by positivity
  rw [S_c_1_family_hbar_v1.normt, div_le_iff₀ hf]
  calc ‖z‖ ^ (l + 2 * j + 2) * ‖w‖ = ‖z‖ ^ 2 * (‖z‖ ^ (l + 2 * j) * ‖w‖) := by ring
    _ ≤ r ^ 2 * (M * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) * (1 / 4) ^ l * (1 / 4) ^ j) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) h (by positivity) (by positivity)
    _ = r ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) * ((l.factorial : ℝ) * ((2 * j).factorial : ℝ)) := by
        ring
    _ ≤ r ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) * ((l + 2 * j + 2).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hff hq

theorem S_c_1_family_hbar_v1.series {k : ℕ} {ι : Type} (hser : T_holo_series_differentiable)
    (W : Set ((Fin k → ℂ) × C1Pt)) (hW : IsOpen W) (F : ι → (Fin k → ℂ) × C1Pt → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) W) (u : ι → ℝ) (hu : Summable u)
    (hb : ∀ i, ∀ q ∈ W, ‖F i q‖ ≤ u i) : DifferentiableOn ℂ (fun q => ∑' i, F i q) W := by
  have hser' := hser
  unfold T_holo_series_differentiable at hser'
  refine (hser' _ ι W F hW hF fun q hq => ?_).1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW q hq
  exact ⟨r, hr, hball, u, hu, fun i y hy => hb i y (hball hy)⟩

theorem S_c_1_family_hbar_v1 (h₁ : T_c_1_family_ops) (h₂ : T_holo_series_differentiable)
    (h₃ : T_c_1_wave_term_bounds) : T_c_1_family_hbar := by
  have hops := h₁
  unfold T_c_1_family_ops at hops
  have hwtb := h₃
  unfold T_c_1_wave_term_bounds at hwtb
  unfold T_c_1_family_hbar
  intro ε hε k U R M N₁ N₂ T hU hR hT hA hB hM hN₁ hN₂
  have hε1 : ‖ε‖ ≤ 1 := by rcases hε with rfl | rfl <;> simp
  have hW : IsOpen (U ×ˢ c1Polydisc (R / 256)) := hU.prod Metric.isOpen_ball
  have hsub : U ×ˢ c1Polydisc (R / 256) ⊆ U ×ˢ c1Polydisc R :=
    Set.prod_mono subset_rfl (Metric.ball_subset_ball (by linarith))
  have hx0 : ∀ x ∈ c1Polydisc (R / 256), ‖x 0‖ ≤ R / 256 := fun x hx =>
    ((norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)).le
  have hcomp : ∀ (X : C1Tensor) (a b : Fin 4), ‖X a b‖ ≤ ‖X‖ := fun X a b =>
    (norm_le_pi_norm (X a) b).trans (norm_le_pi_norm X a)
  -- iterates of the operators keep joint holomorphy
  have hWit : ∀ g : (Fin k → ℂ) → C1Pt → ℂ,
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (U ×ˢ c1Polydisc R) →
      ∀ j : ℕ, DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => (c1WaveStep ε)^[j] (g q.1) q.2)
        (U ×ˢ c1Polydisc R) := by
    intro g hg j
    induction j with
    | zero => exact hg
    | succ j ih =>
      have he : (fun q : (Fin k → ℂ) × C1Pt => (c1WaveStep ε)^[j + 1] (g q.1) q.2) =
          fun q => -ε * (c1D 1 (c1D 1 ((c1WaveStep ε)^[j] (g q.1))) q.2 +
            (c1D 2 (c1D 2 ((c1WaveStep ε)^[j] (g q.1))) q.2 +
              c1D 3 (c1D 3 ((c1WaveStep ε)^[j] (g q.1))) q.2)) := by
        funext q
        rw [Function.iterate_succ_apply']
        rfl
      rw [he]
      have hDD : ∀ a : Fin 4, DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt =>
          c1D a (c1D a ((c1WaveStep ε)^[j] (g q.1))) q.2) (U ×ˢ c1Polydisc R) := fun a =>
        (hops k U R (fun p => c1D a ((c1WaveStep ε)^[j] (g p))) hU
          ((hops k U R (fun p => (c1WaveStep ε)^[j] (g p)) hU ih).1 a)).1 a
      exact ((hDD 1).fun_add ((hDD 2).fun_add (hDD 3))).const_mul (-ε)
  have hD0it : ∀ g : (Fin k → ℂ) → C1Pt → ℂ,
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (U ×ˢ c1Polydisc R) →
      ∀ l : ℕ, DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => (c1D 0)^[l] (g q.1) q.2)
        (U ×ˢ c1Polydisc R) := by
    intro g hg l
    induction l with
    | zero => exact hg
    | succ l ih =>
      have he : (fun q : (Fin k → ℂ) × C1Pt => (c1D 0)^[l + 1] (g q.1) q.2) =
          fun q => c1D 0 ((c1D 0)^[l] (g q.1)) q.2 := by
        funext q
        rw [Function.iterate_succ_apply']
      rw [he]
      exact (hops k U R (fun p => (c1D 0)^[l] (g p)) hU ih).1 0
  have htime : ∀ n : ℕ, Differentiable ℂ (fun q : (Fin k → ℂ) × C1Pt =>
      q.2 0 ^ n / (n.factorial : ℂ)) := by
    intro n
    have he : (fun q : (Fin k → ℂ) × C1Pt => q.2 0 ^ n / (n.factorial : ℂ)) =
        fun q => q.2 0 ^ n * ((n.factorial : ℂ))⁻¹ := by
      funext q
      rw [div_eq_mul_inv]
    rw [he]
    have hc0 : Differentiable ℂ (fun q : (Fin k → ℂ) × C1Pt => q.2 0) := by
      have h := (differentiable_apply 0 : Differentiable ℂ (fun y : C1Pt => y 0)).comp
        (differentiable_snd : Differentiable ℂ (Prod.snd : (Fin k → ℂ) × C1Pt → C1Pt))
      exact h
    exact (hc0.fun_pow n).mul_const _
  refine differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_
  have hAc : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt =>
      c1Comp (c1DataA ε (T q.1)) a b q.2) (U ×ˢ c1Polydisc R) :=
    differentiableOn_pi.1 (differentiableOn_pi.1 hA a) b
  have hBc : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt =>
      c1Comp (c1DataB ε (T q.1)) a b q.2) (U ×ˢ c1Polydisc R) :=
    differentiableOn_pi.1 (differentiableOn_pi.1 hB a) b
  have hTc : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt =>
      c1Comp (T q.1) a b q.2) (U ×ˢ c1Polydisc R) :=
    differentiableOn_pi.1 (differentiableOn_pi.1 hT a) b
  -- the data series
  have hdata : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => ∑' j : ℕ,
      (q.2 0 ^ (2 * j) / ((2 * j).factorial : ℂ) *
          ((c1WaveStep ε)^[j] (c1Comp (c1DataA ε (T q.1)) a b)) (c1AtTime 0 q.2)
        + q.2 0 ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
          ((c1WaveStep ε)^[j] (c1Comp (c1DataB ε (T q.1)) a b)) (c1AtTime 0 q.2)))
      (U ×ˢ c1Polydisc (R / 256)) := by
    refine S_c_1_family_hbar_v1.series h₂ _ hW _ (fun j => ?_)
      (fun j => (N₁ + R / 256 * N₂) * (1 / 16) ^ j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun j q hq => ?_)
    · have hsA := (hops k U R (fun p => (c1WaveStep ε)^[j] (c1Comp (c1DataA ε (T p)) a b)) hU
        (hWit (fun p => c1Comp (c1DataA ε (T p)) a b) hAc j)).2.2
      have hsB := (hops k U R (fun p => (c1WaveStep ε)^[j] (c1Comp (c1DataB ε (T p)) a b)) hU
        (hWit (fun p => c1Comp (c1DataB ε (T p)) a b) hBc j)).2.2
      exact (((htime (2 * j)).differentiableOn.mul hsA).add
        ((htime (2 * j + 1)).differentiableOn.mul hsB)).mono hsub
    · have hp := hq.1
      have hxR := hq.2
      have hA' := (hwtb ε hε1 R N₁ _ hR
        (S_c_1_family_hbar_v1.sect (g := fun p => c1Comp (c1DataA ε (T p)) a b) hAc q.1 hp)
        (fun x hx => (hcomp _ a b).trans (hN₁ q.1 hp x hx)) j 0 q.2 hxR).1
      have hB' := (hwtb ε hε1 R N₂ _ hR
        (S_c_1_family_hbar_v1.sect (g := fun p => c1Comp (c1DataB ε (T p)) a b) hBc q.1 hp)
        (fun x hx => (hcomp _ a b).trans (hN₂ q.1 hp x hx)) j 0 q.2 hxR).1
      have h1 := (S_c_1_family_hbar_v1.dbound N₁ (R / 256) _ _ j (hx0 q.2 hxR) hA').1
      have h2 := (S_c_1_family_hbar_v1.dbound N₂ (R / 256) _ _ j (hx0 q.2 hxR) hB').2
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ N₁ * (1 / 16) ^ j + R / 256 * (N₂ * (1 / 16) ^ j) := add_le_add h1 h2
        _ = (N₁ + R / 256 * N₂) * (1 / 16) ^ j := by ring
  -- the source series
  have hg4 : HasSum (fun n : ℕ => ((1 : ℝ) / 4) ^ n) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum2 : Summable (fun p : ℕ × ℕ => ((1 : ℝ) / 4) ^ p.1 * ((1 : ℝ) / 4) ^ p.2) :=
    hg4.summable.mul_of_nonneg hg4.summable (fun _ => by positivity) (fun _ => by positivity)
  have hsrc : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => ∑' p : ℕ × ℕ,
      q.2 0 ^ (p.1 + 2 * p.2 + 2) / ((p.1 + 2 * p.2 + 2).factorial : ℂ) *
        ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] (c1Comp (T q.1) a b)))) (c1AtTime 0 q.2))
      (U ×ˢ c1Polydisc (R / 256)) := by
    refine S_c_1_family_hbar_v1.series h₂ _ hW _ (fun p => ?_)
      (fun p => (R / 256) ^ 2 * M * ((1 / 4) ^ p.1 * (1 / 4) ^ p.2))
      (hsum2.mul_left _) (fun p q hq => ?_)
    · have h0 := (hops k U R (fun p' => (c1D 0)^[p.1] (c1Comp (T p') a b)) hU
        (hD0it (fun p' => c1Comp (T p') a b) hTc p.1)).2.2
      have h1 := (hops k U R (fun p' => (c1WaveStep ε)^[p.2]
          (c1Slice ((c1D 0)^[p.1] (c1Comp (T p') a b)))) hU
        (hWit (fun p' => c1Slice ((c1D 0)^[p.1] (c1Comp (T p') a b))) h0 p.2)).2.2
      exact ((htime (p.1 + 2 * p.2 + 2)).differentiableOn.mul h1).mono hsub
    · have hp := hq.1
      have hxR := hq.2
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM q.1 hp 0 (Metric.mem_ball_self hR))
      have hS' := (hwtb ε hε1 R M _ hR
        (S_c_1_family_hbar_v1.sect (g := fun p' => c1Comp (T p') a b) hTc q.1 hp)
        (fun x hx => (hcomp _ a b).trans (hM q.1 hp x hx)) p.2 p.1 q.2 hxR).2
      exact S_c_1_family_hbar_v1.sbound M (R / 256) hM0 _ _ p.1 p.2 (hx0 q.2 hxR) hS'
  exact hdata.fun_add (hsrc.const_mul (-2 * ε))

end ProjectiveTwistorEinsteinGerms.Cards
