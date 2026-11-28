module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_ev_norm_pointwise
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_eval_expansion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_unit_circle_coeff

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The mixed component with natural indices, zero outside `a ≤ n`, `j ≤ m`. -/
def S_3_1_residue_component_ev_bounds_v1.comp (n m : ℕ) (U : Spinor.MixedInput ℂ n m)
    (a j : ℕ) : ℂ :=
  if h : a ≤ n ∧ j ≤ m then
    Spinor.mixedComponent ℂ n m ⟨a, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩ U
  else 0

theorem S_3_1_residue_component_ev_bounds_v1.comp_fin' (n m : ℕ) (U : Spinor.MixedInput ℂ n m)
    (a : Fin (n + 1)) (j : Fin (m + 1)) :
    S_3_1_residue_component_ev_bounds_v1.comp n m U a j = Spinor.mixedComponent ℂ n m a j U :=
  dite_eq_left ⟨Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ j.isLt⟩

theorem S_3_1_residue_component_ev_bounds_v1.comp_fin (n m : ℕ) (U : Spinor.MixedInput ℂ n m)
    (a : Fin (n + 1)) (j : Fin (m + 1)) :
    Spinor.mixedComponent ℂ n m a j U = S_3_1_residue_component_ev_bounds_v1.comp n m U a j :=
  (S_3_1_residue_component_ev_bounds_v1.comp_fin' n m U a j).symm

theorem S_3_1_residue_component_ev_bounds_v1.sum_prod_norm (n : ℕ) (ξ : Spinor.Space ℂ) :
    ∑ s : Fin n → Fin 2, ∏ i, ‖ξ (s i)‖ = (‖ξ 0‖ + ‖ξ 1‖) ^ n := by
  calc ∑ s : Fin n → Fin 2, ∏ i, ‖ξ (s i)‖
      = ∑ s ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 2))),
          ∏ i, ‖ξ (s i)‖ := by rw [Fintype.piFinset_univ]
    _ = ∏ _i : Fin n, ∑ k : Fin 2, ‖ξ k‖ :=
        (Finset.prod_univ_sum (fun _ => Finset.univ) (fun _ k => ‖ξ k‖)).symm
    _ = (‖ξ 0‖ + ‖ξ 1‖) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two]

/-- Upper bound of the evaluation by a uniform bound on the components. -/
theorem S_3_1_residue_component_ev_bounds_v1.upper (hexp : T_3_1_residue_eval_expansion)
    (n m : ℕ) (U : Spinor.MixedInput ℂ n m) (K : ℝ)
    (hK : ∀ a j : ℕ, ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ ≤ K)
    (ξ π : Spinor.Space ℂ) :
    ‖Spinor.mixedEvaluation ℂ n m ξ π U‖ ≤
      K * ((‖ξ 0‖ + ‖ξ 1‖) ^ n * (‖π 0‖ + ‖π 1‖) ^ m) := by
  have h := hexp
  unfold T_3_1_residue_eval_expansion at h
  rw [h n m U ξ π]
  calc ‖∑ s : Fin n → Fin 2, ∑ t : Fin m → Fin 2,
          (∏ i, ξ (s i)) * (∏ i, π (t i)) *
            Spinor.mixedComponent ℂ n m (Spinor.onesCount s) (Spinor.onesCount t) U‖
      ≤ ∑ s : Fin n → Fin 2, ∑ t : Fin m → Fin 2,
          (∏ i, ‖ξ (s i)‖) * (∏ i, ‖π (t i)‖) * K := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
        rw [norm_mul, norm_mul, norm_prod, norm_prod,
          S_3_1_residue_component_ev_bounds_v1.comp_fin]
        exact mul_le_mul_of_nonneg_left (hK _ _)
          (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
            (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
    _ = K * ((∑ s : Fin n → Fin 2, ∏ i, ‖ξ (s i)‖) *
          (∑ t : Fin m → Fin 2, ∏ i, ‖π (t i)‖)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        ring
    _ = K * ((‖ξ 0‖ + ‖ξ 1‖) ^ n * (‖π 0‖ + ‖π 1‖) ^ m) := by
        rw [S_3_1_residue_component_ev_bounds_v1.sum_prod_norm,
          S_3_1_residue_component_ev_bounds_v1.sum_prod_norm]

theorem S_3_1_residue_component_ev_bounds_v1.sum_sq_le (ξ : Spinor.Space ℂ)
    (h : ResidueUnitBall ξ) : (‖ξ 0‖ + ‖ξ 1‖) ^ 2 ≤ 2 := by
  have h' : ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ 1 := h
  have e : (‖ξ 0‖ + ‖ξ 1‖) ^ 2 + (‖ξ 0‖ - ‖ξ 1‖) ^ 2 = 2 * (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) := by ring
  linarith [sq_nonneg (‖ξ 0‖ - ‖ξ 1‖)]

/-- `x^n y^m ≤ 2^(r+2)` when `x^2, y^2 ≤ 2` and `n + m = 2r + 4`. -/
theorem S_3_1_residue_component_ev_bounds_v1.pow_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx2 : x ^ 2 ≤ 2) (hy2 : y ^ 2 ≤ 2) (n m r : ℕ) (hnm : n + m = 2 * r + 4) :
    x ^ n * y ^ m ≤ 2 ^ (r + 2) := by
  have hsq : (x ^ n * y ^ m) ^ 2 ≤ (2 ^ (r + 2)) ^ 2 := by
    calc (x ^ n * y ^ m) ^ 2 = (x ^ 2) ^ n * (y ^ 2) ^ m := by ring
      _ ≤ 2 ^ n * 2 ^ m :=
          mul_le_mul (pow_le_pow_left₀ (sq_nonneg x) hx2 n) (pow_le_pow_left₀ (sq_nonneg y) hy2 m)
            (pow_nonneg (sq_nonneg y) m) (pow_nonneg (by norm_num) n)
      _ = (2 ^ (r + 2)) ^ 2 := by
          rw [← pow_add, hnm]
          ring
  exact (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hx n) (pow_nonneg hy m))
    (by positivity) two_ne_zero).mp hsq

/-- Number of slot assignments with exactly `a` ones. -/
def S_3_1_residue_component_ev_bounds_v1.mult (n a : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin n → Fin 2 => (Spinor.onesCount s).val = a)).card

theorem S_3_1_residue_component_ev_bounds_v1.mult_pos (n a : ℕ) (ha : a ≤ n) : 0 < S_3_1_residue_component_ev_bounds_v1.mult n a := by
  apply Finset.card_pos.mpr
  refine ⟨Spinor.canonicalSlots (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (n + 1)), ?_⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [Spinor.onesCount_canonicalSlots]⟩

theorem S_3_1_residue_component_ev_bounds_v1.fiber_sum (n : ℕ) (H : ℕ → ℂ) :
    ∑ s : Fin n → Fin 2, H (Spinor.onesCount s).val =
      ∑ a ∈ Finset.range (n + 1), (S_3_1_residue_component_ev_bounds_v1.mult n a : ℂ) * H a := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun s : Fin n → Fin 2 => (Spinor.onesCount s).val)
    (fun s _ => Finset.mem_range.mpr (Spinor.onesCount s).isLt) H]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

theorem S_3_1_residue_component_ev_bounds_v1.prod_special (n : ℕ) (c x : ℂ) (s : Fin n → Fin 2) :
    ∏ i, c * x ^ ((s i : Fin 2) : ℕ) = c ^ n * x ^ (Spinor.onesCount s).val := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- Coefficient of `x^a y^j` in the evaluation at `((c, c x), (c, c y))`. -/
def S_3_1_residue_component_ev_bounds_v1.coef (n m : ℕ) (U : Spinor.MixedInput ℂ n m) (c : ℂ) (a j : ℕ) : ℂ :=
  (S_3_1_residue_component_ev_bounds_v1.mult n a : ℂ) * (S_3_1_residue_component_ev_bounds_v1.mult m j : ℂ) * c ^ n * c ^ m * S_3_1_residue_component_ev_bounds_v1.comp n m U a j

theorem S_3_1_residue_component_ev_bounds_v1.poly_form (hexp : T_3_1_residue_eval_expansion) (n m : ℕ)
    (U : Spinor.MixedInput ℂ n m) (c x y : ℂ) :
    Spinor.mixedEvaluation ℂ n m (fun k : Fin 2 => c * x ^ (k : ℕ))
        (fun k : Fin 2 => c * y ^ (k : ℕ)) U =
      ∑ a ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (m + 1), S_3_1_residue_component_ev_bounds_v1.coef n m U c a j * y ^ j) * x ^ a := by
  have h := hexp
  unfold T_3_1_residue_eval_expansion at h
  rw [h n m U]
  calc _ = ∑ s : Fin n → Fin 2, ∑ t : Fin m → Fin 2,
          c ^ n * x ^ (Spinor.onesCount s).val * (c ^ m * y ^ (Spinor.onesCount t).val *
            S_3_1_residue_component_ev_bounds_v1.comp n m U (Spinor.onesCount s).val (Spinor.onesCount t).val) := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
        rw [S_3_1_residue_component_ev_bounds_v1.prod_special, S_3_1_residue_component_ev_bounds_v1.prod_special, S_3_1_residue_component_ev_bounds_v1.comp_fin]
        ring
    _ = ∑ s : Fin n → Fin 2, ∑ j ∈ Finset.range (m + 1), (S_3_1_residue_component_ev_bounds_v1.mult m j : ℂ) *
          (c ^ n * x ^ (Spinor.onesCount s).val *
            (c ^ m * y ^ j * S_3_1_residue_component_ev_bounds_v1.comp n m U (Spinor.onesCount s).val j)) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        exact S_3_1_residue_component_ev_bounds_v1.fiber_sum m (fun b => c ^ n * x ^ (Spinor.onesCount s).val *
          (c ^ m * y ^ b * S_3_1_residue_component_ev_bounds_v1.comp n m U (Spinor.onesCount s).val b))
    _ = ∑ a ∈ Finset.range (n + 1), (S_3_1_residue_component_ev_bounds_v1.mult n a : ℂ) *
          ∑ j ∈ Finset.range (m + 1), (S_3_1_residue_component_ev_bounds_v1.mult m j : ℂ) *
            (c ^ n * x ^ a * (c ^ m * y ^ j * S_3_1_residue_component_ev_bounds_v1.comp n m U a j)) :=
        S_3_1_residue_component_ev_bounds_v1.fiber_sum n (fun a => ∑ j ∈ Finset.range (m + 1), (S_3_1_residue_component_ev_bounds_v1.mult m j : ℂ) *
          (c ^ n * x ^ a * (c ^ m * y ^ j * S_3_1_residue_component_ev_bounds_v1.comp n m U a j)))
    _ = _ := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [S_3_1_residue_component_ev_bounds_v1.coef]
        ring

theorem S_3_1_residue_component_ev_bounds_v1.ball_zero : ResidueUnitBall (0 : Spinor.Space ℂ) := by
  show ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 ≤ 1
  norm_num

theorem S_3_1_residue_component_ev_bounds_v1.sqrt_facts :
    (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ ∧ ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
  refine ⟨inv_nonneg.mpr (Real.sqrt_nonneg 2), ?_⟩
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem S_3_1_residue_component_ev_bounds_v1.ball_special (x : ℂ) (hx : ‖x‖ = 1) :
    ResidueUnitBall (fun k : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * x ^ (k : ℕ)) := by
  obtain ⟨hc0, hc2⟩ := S_3_1_residue_component_ev_bounds_v1.sqrt_facts
  show ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * x ^ (0 : ℕ)‖ ^ 2 +
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * x ^ (1 : ℕ)‖ ^ 2 ≤ 1
  rw [pow_zero, mul_one, pow_one, norm_mul, hx, mul_one, Complex.norm_of_nonneg hc0, hc2]
  norm_num

/-- Lower bound: a component is controlled by any bound of the evaluation on the balls. -/
theorem S_3_1_residue_component_ev_bounds_v1.lower (hexp : T_3_1_residue_eval_expansion)
    (huc : T_3_1_residue_unit_circle_coeff) (n m : ℕ) (U : Spinor.MixedInput ℂ n m) (E : ℝ)
    (hE : ∀ ξ π : Spinor.Space ℂ, ResidueUnitBall ξ → ResidueUnitBall π →
      ‖Spinor.mixedEvaluation ℂ n m ξ π U‖ ≤ E)
    (a j : ℕ) (ha : a ≤ n) (hj : j ≤ m) :
    ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ * ((Real.sqrt 2)⁻¹) ^ (n + m) ≤ E := by
  have hu := huc
  unfold T_3_1_residue_unit_circle_coeff at hu
  obtain ⟨hc0, _⟩ := S_3_1_residue_component_ev_bounds_v1.sqrt_facts
  have hstep1 : ∀ y : ℂ, ‖y‖ = 1 → ‖∑ j' ∈ Finset.range (m + 1),
      S_3_1_residue_component_ev_bounds_v1.coef n m U (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) a j' * y ^ j'‖ ≤ E := by
    intro y hy
    refine hu n (fun a' => ∑ j' ∈ Finset.range (m + 1),
      S_3_1_residue_component_ev_bounds_v1.coef n m U (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) a' j' * y ^ j') E (fun x hx => ?_) a ha
    exact (congrArg (‖·‖) (S_3_1_residue_component_ev_bounds_v1.poly_form hexp n m U
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) x y)).symm.le.trans
        (hE _ _ (S_3_1_residue_component_ev_bounds_v1.ball_special x hx) (S_3_1_residue_component_ev_bounds_v1.ball_special y hy))
  have hstep2 := hu m (S_3_1_residue_component_ev_bounds_v1.coef n m U (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) a) E hstep1 j hj
  rw [S_3_1_residue_component_ev_bounds_v1.coef, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_of_nonneg hc0] at hstep2
  have hN : (1 : ℝ) ≤ (S_3_1_residue_component_ev_bounds_v1.mult n a : ℝ) * (S_3_1_residue_component_ev_bounds_v1.mult m j : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (S_3_1_residue_component_ev_bounds_v1.mult_pos n a ha))
      (Nat.one_le_cast.mpr (S_3_1_residue_component_ev_bounds_v1.mult_pos m j hj))
  calc ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ * ((Real.sqrt 2)⁻¹) ^ (n + m)
      = 1 * (((Real.sqrt 2)⁻¹) ^ n * ((Real.sqrt 2)⁻¹) ^ m * ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖) := by
        rw [pow_add]
        ring
    _ ≤ ((S_3_1_residue_component_ev_bounds_v1.mult n a : ℝ) * (S_3_1_residue_component_ev_bounds_v1.mult m j : ℝ)) *
          (((Real.sqrt 2)⁻¹) ^ n * ((Real.sqrt 2)⁻¹) ^ m * ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = (S_3_1_residue_component_ev_bounds_v1.mult n a : ℝ) * (S_3_1_residue_component_ev_bounds_v1.mult m j : ℝ) * ((Real.sqrt 2)⁻¹) ^ n *
          ((Real.sqrt 2)⁻¹) ^ m * ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ := by ring
    _ ≤ E := hstep2

theorem S_3_1_residue_component_ev_bounds_v1.generic_lower (hexp : T_3_1_residue_eval_expansion)
    (huc : T_3_1_residue_unit_circle_coeff) (n m r : ℕ) (hnm : n + m = 2 * r + 4)
    (U : Spinor.MixedInput ℂ n m) (E : ℝ)
    (hE : ∀ ξ π : Spinor.Space ℂ, ResidueUnitBall ξ → ResidueUnitBall π →
      ‖Spinor.mixedEvaluation ℂ n m ξ π U‖ ≤ E) (a j : ℕ) :
    ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ ≤ 2 ^ (r + 2) * E := by
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 0 S_3_1_residue_component_ev_bounds_v1.ball_zero S_3_1_residue_component_ev_bounds_v1.ball_zero)
  by_cases hin : a ≤ n ∧ j ≤ m
  · have hlow := S_3_1_residue_component_ev_bounds_v1.lower hexp huc n m U E hE a j hin.1 hin.2
    obtain ⟨_, hc2⟩ := S_3_1_residue_component_ev_bounds_v1.sqrt_facts
    have hpow : ((Real.sqrt 2)⁻¹) ^ (n + m) * 2 ^ (r + 2) = 1 := by
      rw [hnm, show 2 * r + 4 = 2 * (r + 2) by ring, pow_mul, hc2, ← mul_pow]
      norm_num
    calc ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖
        = ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ * (((Real.sqrt 2)⁻¹) ^ (n + m) * 2 ^ (r + 2)) := by
          rw [hpow, mul_one]
      _ = (‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ * ((Real.sqrt 2)⁻¹) ^ (n + m)) * 2 ^ (r + 2) := by ring
      _ ≤ E * 2 ^ (r + 2) := mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = 2 ^ (r + 2) * E := mul_comm _ _
  · have hz : S_3_1_residue_component_ev_bounds_v1.comp n m U a j = 0 := dite_eq_right hin
    rw [hz, norm_zero]
    positivity

theorem S_3_1_residue_component_ev_bounds_v1.generic_upper (hexp : T_3_1_residue_eval_expansion) (n m r : ℕ)
    (hnm : n + m = 2 * r + 4) (U : Spinor.MixedInput ℂ n m) (K : ℝ)
    (hK : ∀ a j : ℕ, ‖S_3_1_residue_component_ev_bounds_v1.comp n m U a j‖ ≤ K) (ξ π : Spinor.Space ℂ)
    (hξ : ResidueUnitBall ξ) (hπ : ResidueUnitBall π) :
    ‖Spinor.mixedEvaluation ℂ n m ξ π U‖ ≤ 2 ^ (r + 2) * K := by
  have hK0 : 0 ≤ K := by
    have h := hK (n + 1) 0
    rw [show S_3_1_residue_component_ev_bounds_v1.comp n m U (n + 1) 0 = 0 from dite_eq_right (by omega), norm_zero] at h
    exact h
  have hb := S_3_1_residue_component_ev_bounds_v1.pow_bound (‖ξ 0‖ + ‖ξ 1‖) (‖π 0‖ + ‖π 1‖) (by positivity) (by positivity)
    (S_3_1_residue_component_ev_bounds_v1.sum_sq_le ξ hξ) (S_3_1_residue_component_ev_bounds_v1.sum_sq_le π hπ) n m r hnm
  calc ‖Spinor.mixedEvaluation ℂ n m ξ π U‖
      ≤ K * ((‖ξ 0‖ + ‖ξ 1‖) ^ n * (‖π 0‖ + ‖π 1‖) ^ m) := S_3_1_residue_component_ev_bounds_v1.upper hexp n m U K hK ξ π
    _ ≤ K * 2 ^ (r + 2) := mul_le_mul_of_nonneg_left hb hK0
    _ = 2 ^ (r + 2) * K := mul_comm _ _

theorem S_3_1_residue_component_ev_bounds_v1 (hpw : T_3_1_residue_ev_norm_pointwise) (hexp : T_3_1_residue_eval_expansion)
    (huc : T_3_1_residue_unit_circle_coeff) : T_3_1_residue_component_ev_bounds := by
  have hp := hpw
  unfold T_3_1_residue_ev_norm_pointwise at hp
  obtain ⟨hpP, hpM⟩ := hp
  unfold T_3_1_residue_component_ev_bounds
  refine ⟨fun r U => ⟨fun a j => ?_, fun K hK => ?_⟩, fun r U => ⟨fun a j => ?_, fun K hK => ?_⟩⟩
  · exact S_3_1_residue_component_ev_bounds_v1.generic_lower hexp huc (r + 4) r r (by omega) U _ ((hpP r U _).mp le_rfl) a j
  · exact (hpP r U _).mpr (fun ξ π hξ hπ =>
      S_3_1_residue_component_ev_bounds_v1.generic_upper hexp (r + 4) r r (by omega) U K hK ξ π hξ hπ)
  · exact S_3_1_residue_component_ev_bounds_v1.generic_lower hexp huc r (r + 4) r (by omega) U _ ((hpM r U _).mp le_rfl) a j
  · exact (hpM r U _).mpr (fun ξ π hξ hπ =>
      S_3_1_residue_component_ev_bounds_v1.generic_upper hexp r (r + 4) r (by omega) U K hK ξ π hξ hπ)

end ProjectiveTwistorEinsteinGerms.Cards
