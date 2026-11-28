module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_source_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_time_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_term_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_time_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_iterate_bounds
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_wave_source_series_v1.box_eq (ε : ℂ) (f : C1Pt → ℂ) (x : C1Pt) :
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

theorem S_c_1_wave_source_series_v1.fac_step (m n : ℕ) (hn : n = m + 2) :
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

theorem S_c_1_wave_source_series_v1.normt (n m : ℕ) (z w : ℂ) :
    ‖((n.factorial : ℂ))⁻¹ * z ^ m * w‖ = ‖z‖ ^ m * ‖w‖ / (n.factorial : ℝ) := by
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  ring

theorem S_c_1_wave_source_series_v1.P_norm (y : C1Pt) : ‖c1AtTime 0 y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => ?_
  by_cases hj : j = 0
  · subst hj
    simp [c1AtTime]
  · simp only [c1AtTime, Function.update_of_ne hj]
    exact norm_le_pi_norm y j

theorem S_c_1_wave_source_series_v1.P_idem (x : C1Pt) :
    c1AtTime 0 (c1AtTime 0 x) = c1AtTime 0 x := by
  simp [c1AtTime]

theorem S_c_1_wave_source_series_v1.P_diff (y : C1Pt) : DifferentiableAt ℂ (c1AtTime 0) y := by
  have h : (c1AtTime 0 : C1Pt → C1Pt) = fun z => z + (0 - z 0) • (Pi.single 0 1 : C1Pt) := by
    funext z j
    by_cases hj : j = 0
    · subst hj
      simp [c1AtTime]
    · simp [c1AtTime, hj]
  rw [h]
  exact differentiableAt_fun_id.fun_add
    (((differentiableAt_const (0 : ℂ)).fun_sub (differentiableAt_apply (𝕜 := ℂ) 0 y)).smul_const _)

/-- Splitting off the `j = 0` column of a double series. -/
theorem S_c_1_wave_source_series_v1.split0 (c : ℕ × ℕ → ℂ) (D E : ℂ) (hc : HasSum c D)
    (hsh : HasSum (fun p : ℕ × ℕ => c (p.1, p.2 + 1)) E) :
    HasSum (fun l : ℕ => c (l, 0)) (D - E) := by
  have hφ : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2 + 1)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have hvan1 : ∀ p ∉ Set.range (fun p : ℕ × ℕ => (p.1, p.2 + 1)),
      (if p.2 = 0 then (0 : ℂ) else c p) = 0 := by
    intro p hp
    by_cases h : p.2 = 0
    · simp [h]
    · exact (hp (Set.mem_range.mpr
        ⟨(p.1, p.2 - 1), Prod.ext rfl (show p.2 - 1 + 1 = p.2 by omega)⟩)).elim
  have e1 : ((fun p : ℕ × ℕ => if p.2 = 0 then (0 : ℂ) else c p) ∘
      fun p : ℕ × ℕ => (p.1, p.2 + 1)) = fun p => c (p.1, p.2 + 1) := by
    funext p
    simp
  have h1 : HasSum (fun p : ℕ × ℕ => if p.2 = 0 then (0 : ℂ) else c p) E :=
    (hφ.hasSum_iff hvan1).mp (by rw [e1]; exact hsh)
  have e0 : (fun p : ℕ × ℕ => if p.2 = 0 then c p else 0) =
      fun p => c p - (if p.2 = 0 then (0 : ℂ) else c p) := by
    funext p
    split_ifs <;> simp
  have h0 : HasSum (fun p : ℕ × ℕ => if p.2 = 0 then c p else 0) (D - E) := by
    rw [e0]
    exact hc.sub h1
  have hψ : Function.Injective (fun l : ℕ => (l, 0)) := fun a b h => (Prod.mk.inj h).1
  have hvan0 : ∀ p ∉ Set.range (fun l : ℕ => (l, 0)), (if p.2 = 0 then c p else 0) = 0 := by
    intro p hp
    by_cases h : p.2 = 0
    · exact (hp (Set.mem_range.mpr ⟨p.1, Prod.ext rfl (show 0 = p.2 from h.symm)⟩)).elim
    · simp [h]
  have e2 : ((fun p : ℕ × ℕ => if p.2 = 0 then c p else 0) ∘ fun l : ℕ => (l, 0)) =
      fun l => c (l, 0) := by
    funext l
    simp
  rw [← e2]
  exact (hψ.hasSum_iff hvan0).mpr h0

theorem S_c_1_wave_source_series_v1 (h₁ : T_c_1_time_series) (h₂ : T_c_1_wave_term_bounds)
    (h₃ : T_c_1_time_taylor) (h₄ : T_c_1_iterate_bounds) : T_c_1_wave_source_series := by
  have hts := h₁
  unfold T_c_1_time_series at hts
  have hwtb := h₂
  unfold T_c_1_wave_term_bounds at hwtb
  have htay := h₃
  unfold T_c_1_time_taylor at htay
  have hib := h₄
  unfold T_c_1_iterate_bounds at hib
  unfold T_c_1_wave_source_series
  intro ε hε R M g hR hg hM Q hQ
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε1 : ‖ε‖ ≤ 1 := by rcases hε with rfl | rfl <;> simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_ball_self hR))
  have hUR : c1Polydisc (R / 256) ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  have hx0le : ∀ x ∈ c1Polydisc (R / 256), ‖x 0‖ ≤ R / 256 := fun x hx =>
    ((norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)).le
  have hPR : ∀ y ∈ c1Polydisc R, c1AtTime 0 y ∈ c1Polydisc R := fun y hy =>
    mem_ball_zero_iff.mpr ((S_c_1_wave_source_series_v1.P_norm y).trans_lt
      (mem_ball_zero_iff.mp hy))
  have hG : ∀ p : ℕ × ℕ, DifferentiableOn ℂ
      ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g))) (c1Polydisc (R / 256)) := by
    intro p
    have hD : DifferentiableOn ℂ ((c1D 0)^[p.1] g) (c1Polydisc R) :=
      (hib.1 _ g Metric.isOpen_ball hg p.1).1 0
    have hS : DifferentiableOn ℂ (c1Slice ((c1D 0)^[p.1] g)) (c1Polydisc R) := fun y hy =>
      ((hD.differentiableAt (Metric.isOpen_ball.mem_nhds (hPR y hy))).comp y
        (S_c_1_wave_source_series_v1.P_diff y)).differentiableWithinAt
    exact ((hib.1 _ _ Metric.isOpen_ball hS p.2).2.1 ε).mono hUR
  have hbS' : ∀ (l j : ℕ), ∀ x ∈ c1Polydisc (R / 256),
      ‖((l + 2 * j + 2).factorial : ℂ)⁻¹ * x 0 ^ (l + 2 * j + 2) *
        (c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) (c1AtTime 0 x)‖ ≤
        (R / 256) ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) := by
    intro l j x hx
    have hf : (0 : ℝ) < ((l + 2 * j + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hff : (l.factorial : ℝ) * ((2 * j).factorial : ℝ) ≤
        ((l + 2 * j + 2).factorial : ℝ) := by
      have h1 : l.factorial * (2 * j).factorial ≤ (l + 2 * j).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add l (2 * j))
      have h2 : (l + 2 * j).factorial ≤ (l + 2 * j + 2).factorial := Nat.factorial_le (by omega)
      exact_mod_cast h1.trans h2
    rw [S_c_1_wave_source_series_v1.normt, div_le_iff₀ hf]
    have h := (hwtb ε hε1 R M g hR hg hM j l x hx).2
    have hq : (0 : ℝ) ≤ (R / 256) ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) :=
      mul_nonneg (mul_nonneg (by positivity) hM0) (by positivity)
    calc ‖x 0‖ ^ (l + 2 * j + 2) *
          ‖(c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) (c1AtTime 0 x)‖
        = ‖x 0‖ ^ 2 * (‖x 0‖ ^ (l + 2 * j) *
          ‖(c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) (c1AtTime 0 x)‖) := by ring
      _ ≤ (R / 256) ^ 2 * (M * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) * (1 / 4) ^ l *
            (1 / 4) ^ j) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hx0le x hx) 2) h (by positivity)
            (by positivity)
      _ = (R / 256) ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) *
            ((l.factorial : ℝ) * ((2 * j).factorial : ℝ)) := by ring
      _ ≤ (R / 256) ^ 2 * M * ((1 / 4) ^ l * (1 / 4) ^ j) *
            ((l + 2 * j + 2).factorial : ℝ) := mul_le_mul_of_nonneg_left hff hq
  have hbS : ∀ p : ℕ × ℕ, ∀ x ∈ c1Polydisc (R / 256),
      ‖((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2 + 2) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x)‖ ≤
        (R / 256) ^ 2 * M * ((1 / 4) ^ p.1 * (1 / 4) ^ p.2) := fun p => hbS' p.1 p.2
  have hg4 : HasSum (fun n : ℕ => ((1 : ℝ) / 4) ^ n) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum2 : Summable (fun p : ℕ × ℕ => ((1 : ℝ) / 4) ^ p.1 * ((1 : ℝ) / 4) ^ p.2) :=
    hg4.summable.mul_of_nonneg hg4.summable (fun _ => by positivity) (fun _ => by positivity)
  have hprod : HasSum (fun p : ℕ × ℕ => ((1 : ℝ) / 4) ^ p.1 * ((1 : ℝ) / 4) ^ p.2)
      ((1 - 1 / 4)⁻¹ * (1 - 1 / 4)⁻¹) := hg4.mul hg4 hsum2
  obtain ⟨hdiff, hall⟩ := hts (ℕ × ℕ) (R / 256)
    (fun p => ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹) (fun p => p.1 + 2 * p.2 + 2)
    (fun p => (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g))) _ hG
    (hsum2.mul_left ((R / 256) ^ 2 * M)) hbS
  have hQ' : Q = fun x => ∑' p : ℕ × ℕ, ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ *
      x 0 ^ (p.1 + 2 * p.2 + 2) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x) := by
    rw [hQ]
    funext x
    congr 1
    funext p
    ring
  refine ⟨hQ' ▸ hdiff, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hall x hx
  have h0' : HasSum (fun p : ℕ × ℕ => ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ *
      x 0 ^ (p.1 + 2 * p.2 + 2) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x)) (Q x) := hQ' ▸ h0
  have h1' : HasSum (fun p : ℕ × ℕ => ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ *
      ((p.1 + 2 * p.2 + 2 : ℕ) : ℂ) * x 0 ^ (p.1 + 2 * p.2 + 2 - 1) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x)) (c1D 0 Q x) :=
    hQ' ▸ h1
  have h2' : HasSum (fun p : ℕ × ℕ => ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ *
      ((p.1 + 2 * p.2 + 2 : ℕ) : ℂ) * ((p.1 + 2 * p.2 + 2 - 1 : ℕ) : ℂ) *
        x 0 ^ (p.1 + 2 * p.2 + 2 - 1 - 1) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x))
      (c1D 0 (c1D 0 Q) x) := hQ' ▸ h2
  have h3' : ∀ a : Fin 4, a ≠ 0 → HasSum (fun p : ℕ × ℕ =>
      ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2 + 2) *
        c1D a (c1D a ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)))) (c1AtTime 0 x))
      (c1D a (c1D a Q) x) := hQ' ▸ h3
  refine ⟨?_, ?_, ?_⟩
  · -- the equation
    have e1 : (fun p : ℕ × ℕ => ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ *
        ((p.1 + 2 * p.2 + 2 : ℕ) : ℂ) * ((p.1 + 2 * p.2 + 2 - 1 : ℕ) : ℂ) *
          x 0 ^ (p.1 + 2 * p.2 + 2 - 1 - 1) *
          (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x)) =
        fun p : ℕ × ℕ => ((p.1 + 2 * p.2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2) *
          (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x) := by
      funext p
      rw [S_c_1_wave_source_series_v1.fac_step (p.1 + 2 * p.2) (p.1 + 2 * p.2 + 2) rfl,
        show p.1 + 2 * p.2 + 2 - 1 - 1 = p.1 + 2 * p.2 by omega]
    rw [e1] at h2'
    have hs := (h3' 1 (by decide)).add ((h3' 2 (by decide)).add (h3' 3 (by decide)))
    have hsh := hs.mul_left (-ε)
    have e2 : (fun p : ℕ × ℕ => -ε *
        (((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2 + 2) *
          c1D 1 (c1D 1 ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)))) (c1AtTime 0 x) +
        (((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2 + 2) *
          c1D 2 (c1D 2 ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)))) (c1AtTime 0 x) +
        ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2 + 2) *
          c1D 3 (c1D 3 ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)))) (c1AtTime 0 x)))) =
        fun p : ℕ × ℕ => ((p.1 + 2 * (p.2 + 1)).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * (p.2 + 1)) *
          (c1WaveStep ε)^[p.2 + 1] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x) := by
      funext p
      rw [show p.1 + 2 * (p.2 + 1) = p.1 + 2 * p.2 + 2 by ring, Function.iterate_succ_apply']
      show _ = _ * (-ε * (c1D 1 (c1D 1 ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g))))
        (c1AtTime 0 x) + (c1D 2 (c1D 2 ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g))))
        (c1AtTime 0 x) + c1D 3 (c1D 3 ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g))))
        (c1AtTime 0 x))))
      ring
    have hsh2 : HasSum (fun p : ℕ × ℕ => ((p.1 + 2 * (p.2 + 1)).factorial : ℂ)⁻¹ *
        x 0 ^ (p.1 + 2 * (p.2 + 1)) *
          (c1WaveStep ε)^[p.2 + 1] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x))
        (-ε * (c1D 1 (c1D 1 Q) x + (c1D 2 (c1D 2 Q) x + c1D 3 (c1D 3 Q) x))) := by
      rw [← e2]
      exact hsh
    have hspl := S_c_1_wave_source_series_v1.split0 (fun p : ℕ × ℕ =>
      ((p.1 + 2 * p.2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x)) _ _ h2' hsh2
    have e3 : (fun l : ℕ => ((l + 2 * 0).factorial : ℂ)⁻¹ * x 0 ^ (l + 2 * 0) *
        (c1WaveStep ε)^[0] (c1Slice ((c1D 0)^[l] g)) (c1AtTime 0 x)) =
        fun l : ℕ => x 0 ^ l / (l.factorial : ℂ) * (c1D 0)^[l] g (c1AtTime 0 x) := by
      funext l
      simp only [mul_zero, add_zero, Function.iterate_zero, id_eq]
      show _ * (c1D 0)^[l] g (c1AtTime 0 (c1AtTime 0 x)) = _
      rw [S_c_1_wave_source_series_v1.P_idem]
      ring
    have hspl' : HasSum (fun l : ℕ => ((l + 2 * 0).factorial : ℂ)⁻¹ * x 0 ^ (l + 2 * 0) *
        (c1WaveStep ε)^[0] (c1Slice ((c1D 0)^[l] g)) (c1AtTime 0 x))
        (c1D 0 (c1D 0 Q) x - -ε * (c1D 1 (c1D 1 Q) x + (c1D 2 (c1D 2 Q) x +
          c1D 3 (c1D 3 Q) x))) := hspl
    rw [e3] at hspl'
    have key := hspl'.unique (htay R g hg x (hUR hx))
    rw [S_c_1_wave_source_series_v1.box_eq]
    linear_combination ε⁻¹ * key - (c1D 1 (c1D 1 Q) x + (c1D 2 (c1D 2 Q) x +
      c1D 3 (c1D 3 Q) x)) * inv_mul_cancel₀ hε0
  · have nQ := h0'.norm_le_of_bounded (hprod.mul_left ((R / 256) ^ 2 * M)) (fun p => hbS p x hx)
    have h43 : (1 - (1 : ℝ) / 4)⁻¹ = 4 / 3 := by norm_num
    rw [h43] at nQ
    nlinarith [mul_nonneg (sq_nonneg R) hM0]
  · intro hx0
    have hz : ∀ p : ℕ × ℕ, ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ * x 0 ^ (p.1 + 2 * p.2 + 2) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x) = 0 := fun p => by
      rw [hx0, zero_pow (by omega), mul_zero, zero_mul]
    have hz' : ∀ p : ℕ × ℕ, ((p.1 + 2 * p.2 + 2).factorial : ℂ)⁻¹ *
        ((p.1 + 2 * p.2 + 2 : ℕ) : ℂ) * x 0 ^ (p.1 + 2 * p.2 + 2 - 1) *
        (c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g)) (c1AtTime 0 x) = 0 := fun p => by
      rw [hx0, zero_pow (by omega), mul_zero, zero_mul]
    exact ⟨h0'.unique (by simp only [hz]; exact hasSum_zero),
      h1'.unique (by simp only [hz']; exact hasSum_zero)⟩

end ProjectiveTwistorEinsteinGerms.Cards
