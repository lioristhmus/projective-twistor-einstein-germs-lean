module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_seed_primitives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_iff_exp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_exp_transfer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Set Filter
open scoped Topology BigOperators

private class FT13SeedPrimCtx : Prop where
  u1 : T_3_1_residue_contour_rep_independent
  u2 : T_3_1_residue_correspondence
  u3 : T_3_1_residue_encoder_supported
  u4 : T_3_1_residue_factorial_iff_exp
  u5 : T_5_derived_dual_exp_transfer
  u6 : T_5_jet_coeff_basic
  u7 : T_5_poly_pderiv_hom
  u8 : T_5_symbol_correction
  u9 : T_6_jet_coeff_trunc_formula
  u10 : T_6_jet_trunc_ring_hom
  u11 : T_holo_series_differentiable
  u12 : T_holo_series_fderiv

private abbrev C_3_1_residue_contour_rep_independent [h : FT13SeedPrimCtx] : T_3_1_residue_contour_rep_independent := h.u1
private abbrev C_3_1_residue_correspondence [h : FT13SeedPrimCtx] : T_3_1_residue_correspondence := h.u2
private abbrev C_3_1_residue_encoder_supported [h : FT13SeedPrimCtx] : T_3_1_residue_encoder_supported := h.u3
private abbrev C_3_1_residue_factorial_iff_exp [h : FT13SeedPrimCtx] : T_3_1_residue_factorial_iff_exp := h.u4
private abbrev C_5_derived_dual_exp_transfer [h : FT13SeedPrimCtx] : T_5_derived_dual_exp_transfer := h.u5
private abbrev C_5_jet_coeff_basic [h : FT13SeedPrimCtx] : T_5_jet_coeff_basic := h.u6
private abbrev C_5_poly_pderiv_hom [h : FT13SeedPrimCtx] : T_5_poly_pderiv_hom := h.u7
private abbrev C_5_symbol_correction [h : FT13SeedPrimCtx] : T_5_symbol_correction := h.u8
private abbrev C_6_jet_coeff_trunc_formula [h : FT13SeedPrimCtx] : T_6_jet_coeff_trunc_formula := h.u9
private abbrev C_6_jet_trunc_ring_hom [h : FT13SeedPrimCtx] : T_6_jet_trunc_ring_hom := h.u10
private abbrev C_holo_series_differentiable [h : FT13SeedPrimCtx] : T_holo_series_differentiable := h.u11
private abbrev C_holo_series_fderiv [h : FT13SeedPrimCtx] : T_holo_series_fderiv := h.u12


/-! ## Part 1: Elementary binomial and polynomial derivative helpers -/

private theorem sp_fin2_cases (a : SpinIndex) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem sp_constCoeff_smul (c : ℂ) (P : D5Poly) :
    MvPolynomial.constantCoeff (c • P) = c * MvPolynomial.constantCoeff P := by
  rw [Algebra.smul_def, map_mul]
  change MvPolynomial.constantCoeff (MvPolynomial.C c) * _ = _
  rw [MvPolynomial.constantCoeff_C]

private theorem sp_wRayD_smul (k : MPt) (c : ℂ) (P : D5Poly) :
    wRayD k (c • P) = c • wRayD k P :=
  (wRayD k).toLinearMap.map_smul c P

private theorem sp_sum_swap {M : Type*} [AddCommMonoid M] (f : Index → M) :
    ∑ a : Index, f a.swap = ∑ a : Index, f a :=
  Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) f

private theorem sp_countP_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).countP p = ∑ i : Fin n, if p (f i) = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ]
    split_ifs <;> omega

private theorem sp_choose_mul_sub (n k : ℕ) :
    (n - k) * n.choose k = n * (n - 1).choose k := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ l =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel]
      cases m with
      | zero => cases l <;> simp
      | succ m' =>
        have h1 : (m' + 1 - l) * (m' + 1).choose l = (m' + 1) * m'.choose l := by
          simpa only [Nat.add_sub_cancel] using ih l
        have h2 : (m' + 1 - (l + 1)) * (m' + 1).choose (l + 1) = (m' + 1) * m'.choose (l + 1) := by
          simpa only [Nat.add_sub_cancel] using ih (l + 1)
        have h3 : (m' + 1).choose (l + 1) = m'.choose l + m'.choose (l + 1) :=
          Nat.choose_succ_succ m' l
        rw [Nat.choose_succ_succ (m' + 1) l]
        rcases le_or_gt l m' with hl | hl
        · have hsub1 : m' + 1 - l = (m' - l) + 1 := by omega
          have hsub2 : m' + 1 - (l + 1) = m' - l := by omega
          rw [hsub1] at h1 ⊢
          rw [hsub2] at h2
          have hmul : (m' + 1) * (m' + 1).choose (l + 1) =
              (m' + 1) * m'.choose l + (m' + 1) * m'.choose (l + 1) := by
            rw [← mul_add, ← h3]
          change (m' - l + 1) * ((m' + 1).choose l + (m' + 1).choose (l + 1)) =
            (m' + 1 + 1) * (m' + 1).choose (l + 1)
          have hlhs : (m' - l + 1) * ((m' + 1).choose l + (m' + 1).choose (l + 1)) =
              (m' - l + 1) * (m' + 1).choose l + (m' - l) * (m' + 1).choose (l + 1) +
                (m' + 1).choose (l + 1) := by ring
          rw [hlhs, h1, h2, ← hmul]
          ring
        · have hz1 : (m' + 1).choose (l + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hsub0 : m' + 1 - l = 0 := by omega
          rw [hz1, hsub0]
          simp

private theorem sp_choose_mul_k (n k : ℕ) (hk : 1 ≤ k) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  cases k with
  | zero => omega
  | succ l =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      clear hk
      induction m generalizing l with
      | zero =>
        cases l with
        | zero => simp
        | succ n => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < n + 2)]
      | succ m' ih =>
        rw [Nat.choose_succ_succ (m' + 1) l]
        cases l with
        | zero => simp; omega
        | succ l' =>
          have h1 := ih l'
          have h2 := ih (l' + 1)
          have h3 : (m' + 1).choose (l' + 1) = m'.choose l' + m'.choose (l' + 1) :=
            Nat.choose_succ_succ m' l'
          have hmul : (m' + 1) * (m' + 1).choose (l' + 1) =
              (m' + 1) * m'.choose l' + (m' + 1) * m'.choose (l' + 1) := by
            rw [← mul_add, ← h3]
          change (l' + 2) * ((m' + 1).choose (l' + 1) + (m' + 1).choose (l' + 2)) =
            (m' + 2) * (m' + 1).choose (l' + 1)
          linarith

private theorem sp_pderiv_comm (a b : Index) (P : D5Poly) :
    d5PD a (d5PD b P) = d5PD b (d5PD a P) := by
  change MvPolynomial.pderiv a (MvPolynomial.pderiv b P) =
    MvPolynomial.pderiv b (MvPolynomial.pderiv a P)
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hab : a = b
  · subst hab; rfl
  · rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
      MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
    have hsub : d - Finsupp.single b 1 - Finsupp.single a 1 =
        d - Finsupp.single a 1 - Finsupp.single b 1 := by
      ext k; simp only [Finsupp.tsub_apply]; exact Nat.sub_right_comm _ _ _
    have hda : (d - Finsupp.single b 1 : Index →₀ ℕ) a = d a := by
      simp [Finsupp.tsub_apply, Ne.symm hab]
    have hdb : (d - Finsupp.single a 1 : Index →₀ ℕ) b = d b := by
      simp [Finsupp.tsub_apply, hab]
    rw [hsub, hda, hdb]; congr 1; ring

private theorem sp_pderiv_X_pow (c a : Index) (n : ℕ) :
    MvPolynomial.pderiv c ((MvPolynomial.X a : D5Poly) ^ n) =
      if a = c then (n : ℂ) • (MvPolynomial.X a : D5Poly) ^ (n - 1) else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    split_ifs with h
    · simp [h, Algebra.smul_def, mul_comm]
    · simp [h]

private theorem sp_d5IterPD_add (l : List Index) (P Q : D5Poly) :
    d5IterPD l (P + Q) = d5IterPD l P + d5IterPD l Q := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [d5IterPD, List.foldr_cons] at ih ⊢; rw [ih, map_add]

private theorem sp_d5IterPD_sub (l : List Index) (P Q : D5Poly) :
    d5IterPD l (P - Q) = d5IterPD l P - d5IterPD l Q := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [d5IterPD, List.foldr_cons] at ih ⊢; rw [ih, map_sub]

private theorem sp_d5IterPD_smul (l : List Index) (c : ℂ) (P : D5Poly) :
    d5IterPD l (c • P) = c • d5IterPD l P := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [d5IterPD, List.foldr_cons] at ih ⊢
    rw [ih]
    exact (MvPolynomial.pderiv a).toLinearMap.map_smul c _

private theorem sp_d5IterPD_zero (l : List Index) :
    d5IterPD l (0 : D5Poly) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [d5IterPD, List.foldr_cons] at ih ⊢; rw [ih, map_zero]

private theorem sp_d5IterPD_append (l₁ l₂ : List Index) (P : D5Poly) :
    d5IterPD (l₁ ++ l₂) P = d5IterPD l₁ (d5IterPD l₂ P) := by
  induction l₁ with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, d5IterPD, List.foldr_cons] at ih ⊢; rw [ih]

/-! ## Part 2: The binomial `ζ`-coefficient polynomial `spZetaCoeff` -/

private def spZetaCoeff (n₁ n₂ j : ℕ) : D5Poly :=
  ∑ k ∈ Finset.range (j + 1),
    (((n₁.choose k * n₂.choose (j - k) : ℕ) : ℂ)) •
      ((MvPolynomial.X (0, 0) : D5Poly) ^ (n₁ - k) * (MvPolynomial.X (0, 1) : D5Poly) ^ k *
       (MvPolynomial.X (1, 0) : D5Poly) ^ (n₂ - (j - k)) * (MvPolynomial.X (1, 1) : D5Poly) ^ (j - k))

private theorem spZetaCoeff_hom (n₁ n₂ j : ℕ) :
    spZetaCoeff n₁ n₂ j ∈ d5Hom (n₁ + n₂) := by
  apply (d5Hom (n₁ + n₂)).sum_mem
  intro k _
  by_cases h1 : k ≤ n₁
  · by_cases h2 : j - k ≤ n₂
    · apply (d5Hom (n₁ + n₂)).smul_mem
      have hdeg : 1 * (n₁ - k) + 1 * k + 1 * (n₂ - (j - k)) + 1 * (j - k) = n₁ + n₂ := by omega
      rw [← hdeg]
      exact ((((MvPolynomial.isHomogeneous_X ℂ ((0 : SpinIndex), (0 : SpinIndex))).pow (n₁ - k)).mul
        ((MvPolynomial.isHomogeneous_X ℂ ((0 : SpinIndex), (1 : SpinIndex))).pow k)).mul
        ((MvPolynomial.isHomogeneous_X ℂ ((1 : SpinIndex), (0 : SpinIndex))).pow (n₂ - (j - k)))).mul
        ((MvPolynomial.isHomogeneous_X ℂ ((1 : SpinIndex), (1 : SpinIndex))).pow (j - k))
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h2), mul_zero, Nat.cast_zero, zero_smul]
      exact (d5Hom (n₁ + n₂)).zero_mem
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h1), zero_mul, Nat.cast_zero, zero_smul]
    exact (d5Hom (n₁ + n₂)).zero_mem

private theorem spZetaCoeff_eq_zero_of_lt {n₁ n₂ j : ℕ} (h : n₁ + n₂ < j) :
    spZetaCoeff n₁ n₂ j = 0 := by
  unfold spZetaCoeff
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : k ≤ n₁
  · have h2 : n₂ < j - k := by omega
    rw [Nat.choose_eq_zero_of_lt h2, mul_zero, Nat.cast_zero, zero_smul]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h1), zero_mul, Nat.cast_zero, zero_smul]

private theorem spZetaCoeff_eval_sum (n₁ n₂ : ℕ) (x : MPt) (ζ : ℂ) :
    (x (0, 0) + ζ * x (0, 1)) ^ n₁ * (x (1, 0) + ζ * x (1, 1)) ^ n₂ =
      ∑ j ∈ Finset.range (n₁ + n₂ + 1), MvPolynomial.eval x (spZetaCoeff n₁ n₂ j) * ζ ^ j := by
  let F : ℕ → ℕ → ℂ := fun k₁ k₂ =>
    ((n₁.choose k₁ * n₂.choose k₂ : ℕ) : ℂ) *
      (x (0, 0) ^ (n₁ - k₁) * x (0, 1) ^ k₁ * x (1, 0) ^ (n₂ - k₂) * x (1, 1) ^ k₂) *
      ζ ^ (k₁ + k₂)
  have hF0 : ∀ k₁ k₂, (n₁ < k₁ ∨ n₂ < k₂) → F k₁ k₂ = 0 := fun k₁ k₂ h => by
    dsimp only [F]
    rcases h with h1 | h2
    · rw [Nat.choose_eq_zero_of_lt h1, zero_mul, Nat.cast_zero, zero_mul, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt h2, mul_zero, Nat.cast_zero, zero_mul, zero_mul]
  have hlhs : (x (0, 0) + ζ * x (0, 1)) ^ n₁ * (x (1, 0) + ζ * x (1, 1)) ^ n₂ =
      ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1), F k₁ k₂ := by
    have h1 : (x (0, 0) + ζ * x (0, 1)) ^ n₁ =
        ∑ k₁ ∈ Finset.range (n₁ + 1),
          (n₁.choose k₁ : ℂ) * x (0, 0) ^ (n₁ - k₁) * x (0, 1) ^ k₁ * ζ ^ k₁ := by
      rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun k₁ _ => ?_; rw [mul_pow]; ring
    have h2 : (x (1, 0) + ζ * x (1, 1)) ^ n₂ =
        ∑ k₂ ∈ Finset.range (n₂ + 1),
          (n₂.choose k₂ : ℂ) * x (1, 0) ^ (n₂ - k₂) * x (1, 1) ^ k₂ * ζ ^ k₂ := by
      rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun k₂ _ => ?_; rw [mul_pow]; ring
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [F]; push_cast; rw [pow_add]; ring
  have hrhs : (∑ j ∈ Finset.range (n₁ + n₂ + 1), MvPolynomial.eval x (spZetaCoeff n₁ n₂ j) * ζ ^ j) =
      ∑ j ∈ Finset.range (n₁ + n₂ + 1), ∑ k₁ ∈ Finset.range (j + 1), F k₁ (j - k₁) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold spZetaCoeff
    simp only [map_sum, MvPolynomial.smul_eval, map_mul, map_pow, MvPolynomial.eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hle : k₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    dsimp only [F]; rw [Nat.add_sub_of_le hle]
  rw [hlhs, hrhs]
  have h1 : (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1), F k₁ k₂) =
      ∑ k₁ ∈ Finset.range (n₁ + n₂ + 1), ∑ k₂ ∈ Finset.range (n₁ + n₂ + 1 - k₁), F k₁ k₂ := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n₁ + 1 ≤ n₁ + n₂ + 1))]
    · refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      have hk1 : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n₂ + 1 ≤ n₁ + n₂ + 1 - k₁))]
      intro k₂ _ hnot
      exact hF0 k₁ k₂ (Or.inr (by simp only [Finset.mem_range] at hnot; omega))
    · intro k₁ _ hnot
      refine Finset.sum_eq_zero fun k₂ _ =>
        hF0 k₁ k₂ (Or.inl (by simp only [Finset.mem_range] at hnot; omega))
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => ⟨q.2, q.1 - q.2⟩)
    (fun p hp => ?_) (fun q hq => ?_) (fun p _ => ?_) (fun q hq => ?_) (fun p _ => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · ext <;> simp
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    ext
    · simp only; omega
    · rfl
  · simp only [Nat.add_sub_cancel_left]

private theorem sp_pderiv_monom4 (a b c d : ℕ) (idx : Index) :
    d5PD idx ((MvPolynomial.X (0, 0) : D5Poly) ^ a * (MvPolynomial.X (0, 1) : D5Poly) ^ b *
      (MvPolynomial.X (1, 0) : D5Poly) ^ c * (MvPolynomial.X (1, 1) : D5Poly) ^ d) =
    match idx with
    | (0, 0) => (a : ℂ) • ((MvPolynomial.X (0, 0) : D5Poly) ^ (a - 1) * (MvPolynomial.X (0, 1) : D5Poly) ^ b *
        (MvPolynomial.X (1, 0) : D5Poly) ^ c * (MvPolynomial.X (1, 1) : D5Poly) ^ d)
    | (0, 1) => (b : ℂ) • ((MvPolynomial.X (0, 0) : D5Poly) ^ a * (MvPolynomial.X (0, 1) : D5Poly) ^ (b - 1) *
        (MvPolynomial.X (1, 0) : D5Poly) ^ c * (MvPolynomial.X (1, 1) : D5Poly) ^ d)
    | (1, 0) => (c : ℂ) • ((MvPolynomial.X (0, 0) : D5Poly) ^ a * (MvPolynomial.X (0, 1) : D5Poly) ^ b *
        (MvPolynomial.X (1, 0) : D5Poly) ^ (c - 1) * (MvPolynomial.X (1, 1) : D5Poly) ^ d)
    | (1, 1) => (d : ℂ) • ((MvPolynomial.X (0, 0) : D5Poly) ^ a * (MvPolynomial.X (0, 1) : D5Poly) ^ b *
        (MvPolynomial.X (1, 0) : D5Poly) ^ c * (MvPolynomial.X (1, 1) : D5Poly) ^ (d - 1)) := by
  rcases idx with ⟨i1, i2⟩
  change MvPolynomial.pderiv (i1, i2) _ = _
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
    sp_pderiv_X_pow, sp_pderiv_X_pow, sp_pderiv_X_pow, sp_pderiv_X_pow]
  fin_cases i1 <;> fin_cases i2 <;>
    simp [Algebra.smul_def] <;> ring

private theorem spZetaCoeff_pderiv_00 (n₁ n₂ j : ℕ) :
    d5PD (0, 0) (spZetaCoeff n₁ n₂ j) = (n₁ : ℂ) • spZetaCoeff (n₁ - 1) n₂ j := by
  unfold spZetaCoeff
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, sp_pderiv_monom4, smul_smul, smul_smul, Nat.sub_right_comm]
  congr 1
  have hc := congrArg (Nat.cast (R := ℂ)) (sp_choose_mul_sub n₁ k)
  push_cast at hc ⊢
  linear_combination (n₂.choose (j - k) : ℂ) * hc

private theorem spZetaCoeff_pderiv_10 (n₁ n₂ j : ℕ) :
    d5PD (1, 0) (spZetaCoeff n₁ n₂ j) = (n₂ : ℂ) • spZetaCoeff n₁ (n₂ - 1) j := by
  unfold spZetaCoeff
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, sp_pderiv_monom4, smul_smul, smul_smul, Nat.sub_right_comm]
  congr 1
  have hc := congrArg (Nat.cast (R := ℂ)) (sp_choose_mul_sub n₂ (j - k))
  push_cast at hc ⊢
  linear_combination (n₁.choose k : ℂ) * hc

private theorem spZetaCoeff_pderiv_01 (n₁ n₂ j : ℕ) :
    d5PD (0, 1) (spZetaCoeff n₁ n₂ j) =
      if j = 0 then 0 else (n₁ : ℂ) • spZetaCoeff (n₁ - 1) n₂ (j - 1) := by
  cases j with
  | zero =>
    simp only [↓reduceIte, spZetaCoeff, zero_add, Finset.sum_range_one, map_smul,
      sp_pderiv_monom4, Nat.cast_zero, zero_smul, smul_zero]
  | succ j' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold spZetaCoeff
    rw [map_sum, Finset.sum_range_succ', Finset.smul_sum]
    have h0 : d5PD (0, 1) ((((n₁.choose 0 * n₂.choose (j' + 1 - 0) : ℕ) : ℂ)) •
        ((MvPolynomial.X (0, 0) : D5Poly) ^ (n₁ - 0) * (MvPolynomial.X (0, 1) : D5Poly) ^ 0 *
         (MvPolynomial.X (1, 0) : D5Poly) ^ (n₂ - (j' + 1 - 0)) * (MvPolynomial.X (1, 1) : D5Poly) ^ (j' + 1 - 0))) = 0 := by
      rw [map_smul, sp_pderiv_monom4]; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, sp_pderiv_monom4, smul_smul, smul_smul]
    simp only [Nat.succ_sub_succ_eq_sub]
    have hsub : n₁ - (l + 1) = n₁ - 1 - l := by omega
    rw [hsub]
    congr 1
    have hc := congrArg (Nat.cast (R := ℂ)) (sp_choose_mul_k n₁ (l + 1) (Nat.succ_pos l))
    simp only [Nat.add_sub_cancel] at hc
    push_cast at hc ⊢
    linear_combination (n₂.choose (j' - l) : ℂ) * hc

private theorem spZetaCoeff_pderiv_11 (n₁ n₂ j : ℕ) :
    d5PD (1, 1) (spZetaCoeff n₁ n₂ j) =
      if j = 0 then 0 else (n₂ : ℂ) • spZetaCoeff n₁ (n₂ - 1) (j - 1) := by
  cases j with
  | zero =>
    simp only [↓reduceIte, spZetaCoeff, zero_add, Finset.sum_range_one, Nat.sub_self, map_smul,
      sp_pderiv_monom4, Nat.cast_zero, zero_smul, smul_zero]
  | succ j' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold spZetaCoeff
    rw [map_sum, Finset.sum_range_succ, Finset.smul_sum]
    have hlast : d5PD (1, 1) ((((n₁.choose (j' + 1) * n₂.choose (j' + 1 - (j' + 1)) : ℕ) : ℂ)) •
        ((MvPolynomial.X (0, 0) : D5Poly) ^ (n₁ - (j' + 1)) * (MvPolynomial.X (0, 1) : D5Poly) ^ (j' + 1) *
         (MvPolynomial.X (1, 0) : D5Poly) ^ (n₂ - (j' + 1 - (j' + 1))) *
         (MvPolynomial.X (1, 1) : D5Poly) ^ (j' + 1 - (j' + 1)))) = 0 := by
      rw [Nat.sub_self, map_smul, sp_pderiv_monom4]; simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hjk : j' + 1 - k = (j' - k) + 1 := by omega
    rw [map_smul, sp_pderiv_monom4, smul_smul, smul_smul, hjk]
    simp only [Nat.add_sub_cancel]
    have hsub : n₂ - (j' - k + 1) = n₂ - 1 - (j' - k) := by omega
    rw [hsub]
    congr 1
    have hc := congrArg (Nat.cast (R := ℂ)) (sp_choose_mul_k n₂ (j' - k + 1) (Nat.succ_pos _))
    simp only [Nat.add_sub_cancel] at hc
    push_cast at hc ⊢
    linear_combination (n₁.choose k : ℂ) * hc

private theorem spZetaCoeff_wave (n₁ n₂ j : ℕ) :
    d5PD (0, 0) (d5PD (1, 1) (spZetaCoeff n₁ n₂ j)) =
      d5PD (0, 1) (d5PD (1, 0) (spZetaCoeff n₁ n₂ j)) := by
  rw [spZetaCoeff_pderiv_11, spZetaCoeff_pderiv_10]
  cases j with
  | zero => simp [spZetaCoeff_pderiv_01]
  | succ j' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_smul,
      spZetaCoeff_pderiv_00, spZetaCoeff_pderiv_01, smul_smul]

private theorem spZetaCoeff_constCoeff (n₁ n₂ j : ℕ) :
    MvPolynomial.constantCoeff (spZetaCoeff n₁ n₂ j) =
      if n₁ = 0 ∧ n₂ = 0 ∧ j = 0 then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp [spZetaCoeff]
  · by_cases hsum : n₁ + n₂ = 0
    · have hn1 : n₁ = 0 := by omega
      have hn2 : n₂ = 0 := by omega
      have hj : 0 < j := by omega
      rw [spZetaCoeff_eq_zero_of_lt (by omega : n₁ + n₂ < j), map_zero]
    · have hhom : (spZetaCoeff n₁ n₂ j).IsHomogeneous (n₁ + n₂) := spZetaCoeff_hom n₁ n₂ j
      rw [MvPolynomial.constantCoeff_eq]
      exact hhom.coeff_eq_zero (by intro hc; apply hsum; simpa using hc.symm)

private theorem spZetaCoeff_iterPD (l : List Index) (n₁ n₂ j : ℕ) :
    let u0 := l.countP (fun idx => idx.1 == 0)
    let u1 := l.countP (fun idx => idx.1 == 1)
    let p1 := l.countP (fun idx => idx.2 == 1)
    d5IterPD l (spZetaCoeff n₁ n₂ j) =
      if p1 ≤ j then
        (((Nat.descFactorial n₁ u0 * Nat.descFactorial n₂ u1 : ℕ) : ℂ)) •
          spZetaCoeff (n₁ - u0) (n₂ - u1) (j - p1)
      else 0 := by
  induction l with
  | nil => simp [d5IterPD]
  | cons a t ih =>
    rcases a with ⟨a1, a2⟩
    change d5PD (a1, a2) (d5IterPD t (spZetaCoeff n₁ n₂ j)) = _
    rw [ih]
    set u0 := t.countP (fun idx => idx.1 == 0)
    set u1 := t.countP (fun idx => idx.1 == 1)
    set p1 := t.countP (fun idx => idx.2 == 1)
    have hcnt :
        ((a1, a2) :: t).countP (fun idx => idx.1 == 0) = u0 + (if a1 = 0 then 1 else 0) ∧
        ((a1, a2) :: t).countP (fun idx => idx.1 == 1) = u1 + (if a1 = 1 then 1 else 0) ∧
        ((a1, a2) :: t).countP (fun idx => idx.2 == 1) = p1 + (if a2 = 1 then 1 else 0) := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (rcases sp_fin2_cases a1 with rfl | rfl <;> rcases sp_fin2_cases a2 with rfl | rfl <;> simp [u0, u1, p1])
    rw [hcnt.1, hcnt.2.1, hcnt.2.2]
    by_cases hpt : p1 ≤ j
    · simp only [hpt, ↓reduceIte]
      rcases sp_fin2_cases a1 with rfl | rfl <;> rcases sp_fin2_cases a2 with rfl | rfl
      · simp only [↓reduceIte, zero_ne_one, add_zero, map_smul, spZetaCoeff_pderiv_00, smul_smul,
          Nat.sub_sub, hpt]
        congr 1
        rw [Nat.descFactorial_succ]
        push_cast; ring
      · simp only [↓reduceIte, zero_ne_one, add_zero, map_smul, spZetaCoeff_pderiv_01]
        by_cases hj : j - p1 = 0
        · have hnot : ¬ p1 + 1 ≤ j := by omega
          simp [hj, hnot]
        · have hle : p1 + 1 ≤ j := by omega
          simp only [hj, ↓reduceIte, hle, smul_smul, Nat.sub_sub]
          congr 1
          rw [Nat.descFactorial_succ]
          push_cast; ring
      · simp only [one_ne_zero, zero_ne_one, ↓reduceIte, add_zero, map_smul, spZetaCoeff_pderiv_10,
          smul_smul, Nat.sub_sub, hpt]
        congr 1
        rw [Nat.descFactorial_succ]
        push_cast; ring
      · simp only [one_ne_zero, ↓reduceIte, add_zero, map_smul, spZetaCoeff_pderiv_11]
        by_cases hj : j - p1 = 0
        · have hnot : ¬ p1 + 1 ≤ j := by omega
          simp [hj, hnot]
        · have hle : p1 + 1 ≤ j := by omega
          simp only [hj, ↓reduceIte, hle, smul_smul, Nat.sub_sub]
          congr 1
          rw [Nat.descFactorial_succ]
          push_cast; ring
    · simp only [hpt, ↓reduceIte, map_zero]
      have hnot : ¬ p1 + (if a2 = 1 then 1 else 0) ≤ j := by omega
      simp [hnot]

private theorem spZetaCoeff_constCoeff_iterPD (l : List Index) (n₁ n₂ j : ℕ)
    (hlen : l.length = n₁ + n₂) :
    MvPolynomial.constantCoeff (d5IterPD l (spZetaCoeff n₁ n₂ j)) =
      if l.countP (fun idx => idx.1 == 1) = n₂ ∧ l.countP (fun idx => idx.2 == 1) = j then
        (((n₁.factorial * n₂.factorial : ℕ) : ℂ))
      else 0 := by
  have hsum_all : ∀ l' : List Index,
      l'.countP (fun idx => idx.1 == 0) + l'.countP (fun idx => idx.1 == 1) = l'.length := by
    intro l'
    induction l' with
    | nil => simp
    | cons a t ih =>
      rcases a with ⟨a1, a2⟩
      rcases sp_fin2_cases a1 with rfl | rfl <;> simp <;> omega
  have hsum := hsum_all l
  rw [spZetaCoeff_iterPD]
  set u0 := l.countP (fun idx => idx.1 == 0)
  set u1 := l.countP (fun idx => idx.1 == 1)
  set p1 := l.countP (fun idx => idx.2 == 1)
  split_ifs with hp1 hcond hcond2
  · rw [sp_constCoeff_smul, spZetaCoeff_constCoeff]
    rcases hcond with ⟨hu1, hp1_eq⟩
    have hu0 : u0 = n₁ := by omega
    rw [hu0, hu1, hp1_eq, Nat.sub_self, Nat.sub_self, Nat.sub_self]
    simp [Nat.descFactorial_self]
  · rw [sp_constCoeff_smul, spZetaCoeff_constCoeff]
    by_cases hzero : n₁ - u0 = 0 ∧ n₂ - u1 = 0 ∧ j - p1 = 0
    · exfalso; apply hcond; omega
    · simp [hzero]
  · exfalso; exact hp1 hcond2.2.le
  · exact map_zero _

/-! ## Part 3: Curvature, Ricci vanishing, and free records of wave-potential tensors -/

private def spWaveTensor (W : D5Poly) : D5Tensor :=
  fun a b =>
    if a.2 = 1 ∧ b.2 = 1 then (-2 : ℂ) • d5PD (a.1, 0) (d5PD (b.1, 0) W) else 0

private theorem sp_swap_prim {W : D5Poly}
    (hW : d5PD (0, 0) (d5PD (1, 1) W) = d5PD (0, 1) (d5PD (1, 0) W))
    (a b : SpinIndex) :
    d5PD (a, 1) (d5PD (b, 0) W) = d5PD (b, 1) (d5PD (a, 0) W) := by
  rcases sp_fin2_cases a with rfl | rfl <;> rcases sp_fin2_cases b with rfl | rfl
  · rfl
  · rw [← hW, sp_pderiv_comm (0, 0) (1, 1)]
  · rw [sp_pderiv_comm (1, 1) (0, 0), hW]
  · rfl

private theorem sp_swap_prim_three {W : D5Poly}
    (hW : d5PD (0, 0) (d5PD (1, 1) W) = d5PD (0, 1) (d5PD (1, 0) W))
    (a b c d : SpinIndex) :
    d5PD (a, 1) (d5PD (c, 0) (d5PD (b, 0) (d5PD (d, 0) W))) =
      d5PD (b, 1) (d5PD (c, 0) (d5PD (a, 0) (d5PD (d, 0) W))) := by
  calc d5PD (a, 1) (d5PD (c, 0) (d5PD (b, 0) (d5PD (d, 0) W)))
      = d5PD (c, 0) (d5PD (d, 0) (d5PD (a, 1) (d5PD (b, 0) W))) := by
        rw [sp_pderiv_comm (a, 1) (c, 0), sp_pderiv_comm (b, 0) (d, 0),
          sp_pderiv_comm (a, 1) (d, 0)]
    _ = d5PD (c, 0) (d5PD (d, 0) (d5PD (b, 1) (d5PD (a, 0) W))) := by
        rw [sp_swap_prim hW a b]
    _ = d5PD (b, 1) (d5PD (c, 0) (d5PD (a, 0) (d5PD (d, 0) W))) := by
        rw [← sp_pderiv_comm (b, 1) (d, 0), ← sp_pderiv_comm (a, 0) (d, 0),
          ← sp_pderiv_comm (b, 1) (c, 0)]

private theorem sp_swap_prim_four {W : D5Poly}
    (hW : d5PD (0, 0) (d5PD (1, 1) W) = d5PD (0, 1) (d5PD (1, 0) W))
    (a b c d : SpinIndex) :
    d5PD (a, 1) (d5PD (c, 1) (d5PD (b, 0) (d5PD (d, 0) W))) +
      d5PD (b, 1) (d5PD (d, 1) (d5PD (a, 0) (d5PD (c, 0) W))) -
      d5PD (a, 1) (d5PD (d, 1) (d5PD (b, 0) (d5PD (c, 0) W))) -
      d5PD (b, 1) (d5PD (c, 1) (d5PD (a, 0) (d5PD (d, 0) W))) = 0 := by
  have h1 : d5PD (a, 1) (d5PD (c, 1) (d5PD (b, 0) (d5PD (d, 0) W))) =
      d5PD (b, 1) (d5PD (c, 1) (d5PD (a, 0) (d5PD (d, 0) W))) := by
    calc d5PD (a, 1) (d5PD (c, 1) (d5PD (b, 0) (d5PD (d, 0) W)))
        = d5PD (c, 1) (d5PD (d, 0) (d5PD (a, 1) (d5PD (b, 0) W))) := by
          rw [sp_pderiv_comm (a, 1) (c, 1), sp_pderiv_comm (b, 0) (d, 0),
            sp_pderiv_comm (a, 1) (d, 0)]
      _ = d5PD (c, 1) (d5PD (d, 0) (d5PD (b, 1) (d5PD (a, 0) W))) := by
          rw [sp_swap_prim hW a b]
      _ = d5PD (b, 1) (d5PD (c, 1) (d5PD (a, 0) (d5PD (d, 0) W))) := by
          rw [← sp_pderiv_comm (b, 1) (d, 0), ← sp_pderiv_comm (a, 0) (d, 0),
            ← sp_pderiv_comm (b, 1) (c, 1)]
  have h2 : d5PD (b, 1) (d5PD (d, 1) (d5PD (a, 0) (d5PD (c, 0) W))) =
      d5PD (a, 1) (d5PD (d, 1) (d5PD (b, 0) (d5PD (c, 0) W))) := by
    calc d5PD (b, 1) (d5PD (d, 1) (d5PD (a, 0) (d5PD (c, 0) W)))
        = d5PD (d, 1) (d5PD (c, 0) (d5PD (b, 1) (d5PD (a, 0) W))) := by
          rw [sp_pderiv_comm (b, 1) (d, 1), sp_pderiv_comm (a, 0) (c, 0),
            sp_pderiv_comm (b, 1) (c, 0)]
      _ = d5PD (d, 1) (d5PD (c, 0) (d5PD (a, 1) (d5PD (b, 0) W))) := by
          rw [sp_swap_prim hW b a]
      _ = d5PD (a, 1) (d5PD (d, 1) (d5PD (b, 0) (d5PD (c, 0) W))) := by
          rw [← sp_pderiv_comm (a, 1) (c, 0), ← sp_pderiv_comm (b, 0) (c, 0),
            ← sp_pderiv_comm (a, 1) (d, 1)]
  rw [h1, h2]; abel

private theorem spWaveTensor_mem [FT13SeedPrimCtx] {m : ℕ} {W : D5Poly} (hWhom : W ∈ d5Hom (m + 4)) :
    spWaveTensor W ∈ d5SymTF (m + 2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (Submodule.mem_iInf _).mpr fun a => (Submodule.mem_iInf _).mpr fun b => ?_
    change spWaveTensor W a b ∈ d5Hom (m + 2)
    unfold spWaveTensor
    split_ifs
    · apply (d5Hom (m + 2)).smul_mem
      have h1 : d5PD (b.1, 0) W ∈ d5Hom (m + 3) := (C_5_poly_pderiv_hom (m + 4) (b.1, 0) W hWhom).1
      exact (C_5_poly_pderiv_hom (m + 3) (a.1, 0) _ h1).1
    · exact (d5Hom (m + 2)).zero_mem
  · refine (Submodule.mem_iInf _).mpr fun a => (Submodule.mem_iInf _).mpr fun b => ?_
    change spWaveTensor W a b - spWaveTensor W b a = 0
    unfold spWaveTensor
    by_cases h : a.2 = 1 ∧ b.2 = 1
    · have h' : b.2 = 1 ∧ a.2 = 1 := ⟨h.2, h.1⟩
      simp only [h.1, h.2, and_self, ↓reduceIte]
      rw [sp_pderiv_comm (a.1, 0) (b.1, 0), sub_self]
    · have h' : ¬ (b.2 = 1 ∧ a.2 = 1) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
      simp [h, h']
  · change (∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • spWaveTensor W a b) = 0
    refine Finset.sum_eq_zero fun ⟨a1, a2⟩ _ => Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [spWaveTensor, FixedTangent.metricInverse, epsilonUpper, epsilonLower]

private theorem spWaveTensor_linRiemann {W : D5Poly}
    (hW : d5PD (0, 0) (d5PD (1, 1) W) = d5PD (0, 1) (d5PD (1, 0) W))
    (a b c d : Index) :
    d5LinRiemann (spWaveTensor W) a b c d =
      -(epsilonLower a.2 b.2 * epsilonLower c.2 d.2) •
        d5PD (a.1, 0) (d5PD (b.1, 0) (d5PD (c.1, 0) (d5PD (d.1, 0) W))) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  rcases d with ⟨d1, d2⟩
  change (1 / 2 : ℂ) •
    (d5PD (a1, a2) (d5PD (c1, c2) (spWaveTensor W (b1, b2) (d1, d2))) +
     d5PD (b1, b2) (d5PD (d1, d2) (spWaveTensor W (a1, a2) (c1, c2))) -
     d5PD (a1, a2) (d5PD (d1, d2) (spWaveTensor W (b1, b2) (c1, c2))) -
     d5PD (b1, b2) (d5PD (c1, c2) (spWaveTensor W (a1, a2) (d1, d2)))) = _
  have h4comm (p q r s : SpinIndex) :
      d5PD (p, 0) (d5PD (r, 0) (d5PD (q, 0) (d5PD (s, 0) W))) =
        d5PD (p, 0) (d5PD (q, 0) (d5PD (r, 0) (d5PD (s, 0) W))) := by
    rw [sp_pderiv_comm (r, 0) (q, 0)]
  rcases sp_fin2_cases a2 with rfl | rfl <;> rcases sp_fin2_cases b2 with rfl | rfl <;>
    rcases sp_fin2_cases c2 with rfl | rfl <;> rcases sp_fin2_cases d2 with rfl | rfl
  · simp [spWaveTensor, epsilonLower]
  · simp [spWaveTensor, epsilonLower]
  · simp [spWaveTensor, epsilonLower]
  · simp [spWaveTensor, epsilonLower]
  · simp [spWaveTensor, epsilonLower]
  · simp only [spWaveTensor, zero_ne_one, and_false, false_and, and_self,
      ↓reduceIte, map_zero, add_zero, sub_zero, map_smul, smul_smul, epsilonLower]
    rw [h4comm a1 b1 c1 d1]
    norm_num
  · simp only [spWaveTensor, one_ne_zero, zero_ne_one, and_false, false_and, and_self,
      ↓reduceIte, map_zero, add_zero, zero_sub, sub_zero, map_smul, epsilonLower]
    rw [sp_pderiv_comm (d1, 0) (b1, 0), sp_pderiv_comm (d1, 0) (c1, 0),
      smul_neg, smul_smul, ← neg_smul]
    norm_num
  · simp only [spWaveTensor, one_ne_zero, zero_ne_one, false_and, and_self,
      ↓reduceIte, map_zero, add_zero, sub_zero, map_smul, epsilonLower]
    have heq : d5PD (a1, 0) (d5PD (c1, 1) (d5PD (b1, 0) (d5PD (d1, 0) W))) =
        d5PD (a1, 0) (d5PD (d1, 1) (d5PD (b1, 0) (d5PD (c1, 0) W))) := by
      calc d5PD (a1, 0) (d5PD (c1, 1) (d5PD (b1, 0) (d5PD (d1, 0) W)))
          = d5PD (a1, 0) (d5PD (b1, 0) (d5PD (c1, 1) (d5PD (d1, 0) W))) := by
            rw [sp_pderiv_comm (c1, 1) (b1, 0)]
        _ = d5PD (a1, 0) (d5PD (b1, 0) (d5PD (d1, 1) (d5PD (c1, 0) W))) := by
            rw [sp_swap_prim hW c1 d1]
        _ = d5PD (a1, 0) (d5PD (d1, 1) (d5PD (b1, 0) (d5PD (c1, 0) W))) := by
            rw [← sp_pderiv_comm (d1, 1) (b1, 0)]
    rw [heq]; simp
  · simp [spWaveTensor, epsilonLower]
  · simp only [spWaveTensor, one_ne_zero, zero_ne_one, and_false, false_and, and_self,
      ↓reduceIte, map_zero, add_zero, zero_sub, sub_zero, map_smul, epsilonLower]
    rw [sp_pderiv_comm (c1, 0) (a1, 0), sp_pderiv_comm (b1, 0) (a1, 0),
      smul_neg, smul_smul, ← neg_smul]
    norm_num
  · simp only [spWaveTensor, one_ne_zero, zero_ne_one, and_false, false_and, and_self,
      ↓reduceIte, map_zero, zero_add, sub_zero, map_smul, smul_smul, epsilonLower]
    rw [sp_pderiv_comm (d1, 0) (a1, 0), sp_pderiv_comm (d1, 0) (c1, 0),
      sp_pderiv_comm (b1, 0) (a1, 0)]
    norm_num
  · simp only [spWaveTensor, one_ne_zero, zero_ne_one, false_and, and_self,
      ↓reduceIte, map_zero, zero_add, sub_zero, map_smul, epsilonLower]
    have heq : d5PD (b1, 0) (d5PD (d1, 1) (d5PD (a1, 0) (d5PD (c1, 0) W))) =
        d5PD (b1, 0) (d5PD (c1, 1) (d5PD (a1, 0) (d5PD (d1, 0) W))) := by
      calc d5PD (b1, 0) (d5PD (d1, 1) (d5PD (a1, 0) (d5PD (c1, 0) W)))
          = d5PD (b1, 0) (d5PD (a1, 0) (d5PD (d1, 1) (d5PD (c1, 0) W))) := by
            rw [sp_pderiv_comm (d1, 1) (a1, 0)]
        _ = d5PD (b1, 0) (d5PD (a1, 0) (d5PD (c1, 1) (d5PD (d1, 0) W))) := by
            rw [sp_swap_prim hW d1 c1]
        _ = d5PD (b1, 0) (d5PD (c1, 1) (d5PD (a1, 0) (d5PD (d1, 0) W))) := by
            rw [← sp_pderiv_comm (c1, 1) (a1, 0)]
    rw [heq]; simp
  · simp [spWaveTensor, epsilonLower]
  · simp only [spWaveTensor, one_ne_zero, zero_ne_one, and_false, and_self,
      ↓reduceIte, map_zero, add_zero, sub_zero, map_smul, epsilonLower]
    rw [sp_swap_prim_three hW a1 b1 c1 d1]; simp
  · simp only [spWaveTensor, one_ne_zero, zero_ne_one, and_false, and_self,
      ↓reduceIte, map_zero, zero_add, sub_zero, map_smul, epsilonLower]
    rw [sp_swap_prim_three hW b1 a1 d1 c1]; simp
  · simp only [spWaveTensor, and_self, ↓reduceIte, map_smul, epsilonLower]
    rw [← smul_add, ← smul_sub, ← smul_sub, sp_swap_prim_four hW a1 b1 c1 d1]
    simp

private theorem spWaveTensor_linRicci {W : D5Poly}
    (hW : d5PD (0, 0) (d5PD (1, 1) W) = d5PD (0, 1) (d5PD (1, 0) W)) :
    d5LinRicci (spWaveTensor W) = 0 := by
  funext b c
  change (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d •
    d5LinRiemann (spWaveTensor W) a b c d) = 0
  simp_rw [spWaveTensor_linRiemann hW, smul_smul]
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metricInverse,
    epsilonUpper, epsilonLower]
  have hcomm : d5PD (1, 0) (d5PD (b1, 0) (d5PD (c1, 0) (d5PD (0, 0) W))) =
      d5PD (0, 0) (d5PD (b1, 0) (d5PD (c1, 0) (d5PD (1, 0) W))) := by
    rw [sp_pderiv_comm (1, 0) (b1, 0), sp_pderiv_comm (1, 0) (c1, 0),
      sp_pderiv_comm (1, 0) (0, 0), ← sp_pderiv_comm (0, 0) (c1, 0),
      ← sp_pderiv_comm (0, 0) (b1, 0)]
  rcases sp_fin2_cases b2 with rfl | rfl <;> rcases sp_fin2_cases c2 with rfl | rfl <;> simp [hcomm]

private theorem spWaveTensor_linWeyl {W : D5Poly}
    (hW : d5PD (0, 0) (d5PD (1, 1) W) = d5PD (0, 1) (d5PD (1, 0) W))
    (a b c d : Index) :
    d5LinWeyl (spWaveTensor W) a b c d =
      -(epsilonLower a.2 b.2 * epsilonLower c.2 d.2) •
        d5PD (a.1, 0) (d5PD (b.1, 0) (d5PD (c.1, 0) (d5PD (d.1, 0) W))) := by
  have hS : d5Schouten (spWaveTensor W) = 0 := by
    unfold d5Schouten
    simp [spWaveTensor_linRicci hW]
  change d5LinRiemann (spWaveTensor W) a b c d - d5KN (d5Schouten (spWaveTensor W)) a b c d = _
  rw [hS, map_zero]
  change d5LinRiemann (spWaveTensor W) a b c d - 0 = _
  rw [sub_zero]
  exact spWaveTensor_linRiemann hW a b c d

private theorem sp_countP_ofFn_sum {r : ℕ} (u : HighestSpinor.Slots r → SpinIndex)
    (p : Fin r → SpinIndex) :
    let l : List Index :=
      List.ofFn (fun i : Fin r => (u (Sum.inl i), p i)) ++
        [(u (Sum.inr 0), 0), (u (Sum.inr 1), 0), (u (Sum.inr 2), 0), (u (Sum.inr 3), 0)]
    l.length = r + 4 ∧
    l.countP (fun idx => idx.1 == 1) = (HighestSpinor.count u).val ∧
    l.countP (fun idx => idx.2 == 1) = (Spinor.onesCount p).val := by
  intro l
  have hlen : l.length = r + 4 := by simp [l]
  have hp1 : l.countP (fun idx => idx.2 == 1) = (Spinor.onesCount p).val := by
    simp only [l, List.countP_append, List.countP_cons, List.countP_nil]
    have h0 : ((0 : SpinIndex) == 1) = false := rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [sp_countP_ofFn, Spinor.onesCount_eq_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases sp_fin2_cases (p i) with hs | hs <;> simp [hs]
  have hu1 : l.countP (fun idx => idx.1 == 1) = (HighestSpinor.count u).val := by
    simp only [l, List.countP_append, sp_countP_ofFn, List.countP_cons, List.countP_nil]
    rw [HighestSpinor.count, Spinor.onesCount_eq_card, Fintype.card_subtype, Finset.card_filter]
    rw [← Equiv.sum_comp (HighestSpinor.numbering r), Fintype.sum_sum_type,
      Fin.sum_univ_four]
    have hL : (∑ i : Fin r, if (u (Sum.inl i) == 1) = true then 1 else 0) =
        ∑ i : Fin r, if u (Sum.inl i) = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases sp_fin2_cases (u (Sum.inl i)) with hs | hs <;> simp [hs]
    have hR (k : Fin 4) : (if (u (Sum.inr k) == 1) = true then 1 else 0) =
        if u (Sum.inr k) = 1 then 1 else 0 := by
      rcases sp_fin2_cases (u (Sum.inr k)) with hs | hs <;> simp [hs]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hL, hR 0, hR 1, hR 2, hR 3]
    omega
  exact ⟨hlen, hu1, hp1⟩

private def spPosMetric (m a j : ℕ) : D5Tensor :=
  spWaveTensor (spZetaCoeff (m + 4 - a) a j)

private theorem spPosMetric_mem [FT13SeedPrimCtx] {m a : ℕ} (ha : a ≤ m + 4) (j : ℕ) :
    spPosMetric m a j ∈ d5SymTF (m + 2) := by
  have hdeg : m + 4 - a + a = m + 4 := by omega
  have hhom : spZetaCoeff (m + 4 - a) a j ∈ d5Hom (m + 4) :=
    Eq.mp (congrArg (fun k => spZetaCoeff (m + 4 - a) a j ∈ d5Hom k) hdeg)
      (spZetaCoeff_hom (m + 4 - a) a j)
  exact spWaveTensor_mem hhom

private theorem spPosMetric_record {m a j : ℕ} (ha : a ≤ m + 4) (hj : j ≤ m) :
    (∀ a' j', residuePlusComp m (d5RecordFun m (spPosMetric m a j)).1 a' j' =
      if a' = a ∧ j' = j then (((m + 4 - a).factorial * a.factorial : ℕ) : ℂ) else 0) ∧
    (∀ a' j', residueMinusComp m (d5RecordFun m (spPosMetric m a j)).2 a' j' = 0) := by
  let W := spZetaCoeff (m + 4 - a) a j
  have hW : d5PD (0, 0) (d5PD (1, 1) W) = d5PD (0, 1) (d5PD (1, 0) W) :=
    spZetaCoeff_wave (m + 4 - a) a j
  let J := d5RecordJet m (spPosMetric m a j)
  have hJ : ∀ v c1 c2 c3 c4, J v c1 c2 c3 c4 =
      -(epsilonLower c1.2 c2.2 * epsilonLower c3.2 c4.2) *
        MvPolynomial.constantCoeff (d5IterPD
          (List.ofFn v ++ [(c1.1, 0), (c2.1, 0), (c3.1, 0), (c4.1, 0)]) W) := by
    intro v c1 c2 c3 c4
    change MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl (spWaveTensor W) c1 c2 c3 c4)) = _
    rw [spWaveTensor_linWeyl hW c1 c2 c3 c4, sp_d5IterPD_smul, sp_constCoeff_smul,
      sp_d5IterPD_append]
    rfl
  have heps_sum : (-(1 / 4 : ℂ)) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
      epsilonUpper a' b' * epsilonUpper c' d' * (-(epsilonLower a' b' * epsilonLower c' d')) = 1 := by
    norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]
  have hplus_arr : HighestCurvature.plusArray J = fun u p =>
      if (HighestSpinor.count u).val = a ∧ (Spinor.onesCount p).val = j then
        (((m + 4 - a).factorial * a.factorial : ℕ) : ℂ)
      else 0 := by
    funext u p
    unfold HighestCurvature.plusArray OrderZeroCurvature.readPlus
    simp_rw [hJ]
    have hpull : (∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        epsilonUpper a' b' * epsilonUpper c' d' *
          (-(epsilonLower a' b' * epsilonLower c' d') *
            MvPolynomial.constantCoeff (d5IterPD
              (List.ofFn (fun i : Fin m => (u (Sum.inl i), p i)) ++
                [(u (Sum.inr 0), 0), (u (Sum.inr 1), 0), (u (Sum.inr 2), 0), (u (Sum.inr 3), 0)]) W))) =
        (∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
          epsilonUpper a' b' * epsilonUpper c' d' * (-(epsilonLower a' b' * epsilonLower c' d'))) *
          MvPolynomial.constantCoeff (d5IterPD
            (List.ofFn (fun i : Fin m => (u (Sum.inl i), p i)) ++
              [(u (Sum.inr 0), 0), (u (Sum.inr 1), 0), (u (Sum.inr 2), 0), (u (Sum.inr 3), 0)]) W) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, ← mul_assoc, heps_sum, one_mul]
    obtain ⟨hlen, hu1, hp1⟩ := sp_countP_ofFn_sum u p
    rw [spZetaCoeff_constCoeff_iterPD _ (m + 4 - a) a j (by omega), hu1, hp1]
  have hminus_arr : HighestCurvature.minusArray J = 0 := by
    funext u p
    unfold HighestCurvature.minusArray OrderZeroCurvature.readMinus
    simp_rw [hJ]
    have hzero : (∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
        epsilonUpper a' b' * epsilonUpper c' d' *
          (-(epsilonLower (u (Sum.inr 0)) (u (Sum.inr 1)) * epsilonLower (u (Sum.inr 2)) (u (Sum.inr 3))) *
            MvPolynomial.constantCoeff (d5IterPD
              (List.ofFn (fun i : Fin m => (p i, u (Sum.inl i))) ++
                [(a', 0), (b', 0), (c', 0), (d', 0)]) W))) = 0 := by
      have hcomm1 (c' d' : SpinIndex) :
          d5IterPD (List.ofFn (fun i : Fin m => (p i, u (Sum.inl i))) ++
              [(0, 0), (1, 0), (c', 0), (d', 0)]) W =
            d5IterPD (List.ofFn (fun i : Fin m => (p i, u (Sum.inl i))) ++
              [(1, 0), (0, 0), (c', 0), (d', 0)]) W := by
        rw [sp_d5IterPD_append, sp_d5IterPD_append]
        congr 1
        exact sp_pderiv_comm (0, 0) (1, 0) _
      have heu00 : epsilonUpper 0 0 = 0 := by simp [epsilonUpper, epsilonLower]
      have heu01 : epsilonUpper 0 1 = -1 := by simp [epsilonUpper, epsilonLower]
      have heu10 : epsilonUpper 1 0 = 1 := by simp [epsilonUpper, epsilonLower]
      have heu11 : epsilonUpper 1 1 = 0 := by simp [epsilonUpper, epsilonLower]
      simp only [Fin.sum_univ_two, heu00, heu01, heu10, heu11, hcomm1]
      ring
    rw [hzero, mul_zero]; rfl
  have hplus_avg : HighestSpinor.average (HighestCurvature.plusArray J) = HighestCurvature.plusArray J := by
    refine HighestSpinor.average_eq ?_
    rw [hplus_arr]
    refine ⟨fun τ u p => ?_, fun σ u p => ?_, fun i k u p => ?_⟩
    · simp only [HighestSpinor.count_perm]
    · simp only [HighestSpinor.count_perm, Spinor.onesCount_comp]
    · exact Spinor.trace_zero_of_slot_swap
        (fun v => if (HighestSpinor.count v).val = a ∧ (Spinor.onesCount p).val = j then
          (((m + 4 - a).factorial * a.factorial : ℕ) : ℂ) else 0)
        (i := Sum.inl i) (j := Sum.inr k) (by simp)
        (fun v => by simp only [HighestSpinor.count_perm]) u
  constructor
  · intro a' j'
    unfold residuePlusComp
    by_cases hidx : a' ≤ m + 4 ∧ j' ≤ m
    · simp only [hidx.1, hidx.2, and_self, ↓reduceDIte]
      change Spinor.mixedComponent ℂ (m + 4) m ⟨a', _⟩ ⟨j', _⟩
        (HighestCurvature.plusInput (TensorCurvature.components (TensorCurvature.tensor J))) = _
      rw [TensorCurvature.components_tensor]
      unfold HighestCurvature.plusInput HighestSpinor.plusProjection HighestSpinor.inputOf
      rw [Spinor.mixedComponent_inverse, hplus_avg, HighestSpinor.record, hplus_arr]
      simp only [HighestSpinor.count_canonical, Spinor.onesCount_canonicalSlots]
    · simp only [hidx, ↓reduceDIte]
      symm
      exact ite_eq_right fun ⟨ha', hj'⟩ => hidx ⟨ha' ▸ ha, hj' ▸ hj⟩
  · intro a' j'
    unfold residueMinusComp
    by_cases hidx : a' ≤ m ∧ j' ≤ m + 4
    · simp only [hidx.1, hidx.2, and_self, ↓reduceDIte]
      change Spinor.mixedComponent ℂ m (m + 4) ⟨a', _⟩ ⟨j', _⟩
        (HighestCurvature.minusInput (TensorCurvature.components (TensorCurvature.tensor J))) = 0
      rw [TensorCurvature.components_tensor]
      unfold HighestCurvature.minusInput HighestSpinor.minusProjection HighestSpinor.plusProjection
        HighestSpinor.inputOf
      rw [hminus_arr]
      have havg0 : HighestSpinor.average (0 : HighestSpinor.Array m) = 0 := by
        funext u p; simp [HighestSpinor.average]
      rw [havg0]
      have hrec0 : HighestSpinor.record (0 : HighestSpinor.Array m) = 0 := by
        funext k; rfl
      rw [hrec0, map_zero, map_zero, map_zero]
    · simp only [hidx, ↓reduceDIte]

/-! ## Part 4: Explicit polynomial primitives for positive basis monomials -/

private def spFlatRayDir (q : K5Dir) : MPt := fun idx =>
  match idx with
  | (0, 0) => q 0 * q 1
  | (0, 1) => -q 0
  | (1, 0) => -q 1
  | (1, 1) => 1

private def spPosP (p a k : ℕ) (ϱ : ℂ) : D5Poly :=
  (a : ℂ) • spZetaCoeff (p - a) (a - 1) k -
    (((p - a : ℕ) : ℂ) * ϱ) • spZetaCoeff (p - a - 1) a k

private def spPosU00 (m a j : ℕ) (q : K5Dir) : D5Poly :=
  - ∑ k ∈ Finset.Ico (j + 1) (m + 4), (q 1 ^ (k - (j + 1))) • spPosP (m + 4) a k (q 0)

private def spPosU10 (m a j : ℕ) (q : K5Dir) : D5Poly :=
  ∑ k ∈ Finset.range (j + 1), (q 1 ^ (j + 2 - k)) • spPosP (m + 4) a k (q 0)

private def spPosU01 (m a j : ℕ) (q : K5Dir) : D5Poly :=
  - ∑ k ∈ Finset.Ico (j + 1) (m + 4), (q 1 ^ (k - (j + 1))) •
    (((a : ℂ) * q 0) • spZetaCoeff (m + 4 - a) (a - 1) k -
      (((m + 4 - a : ℕ) : ℂ)) • spZetaCoeff (m + 4 - a - 1) a k)

private theorem spPosP_hom {m a : ℕ} (ha : a ≤ m + 4) (k : ℕ) (ϱ : ℂ) :
    spPosP (m + 4) a k ϱ ∈ d5Hom (m + 3) := by
  apply (d5Hom (m + 3)).sub_mem
  · cases a with
    | zero => simp [(d5Hom (m + 3)).zero_mem]
    | succ a' =>
      apply (d5Hom (m + 3)).smul_mem
      have hdeg : m + 4 - (a' + 1) + (a' + 1 - 1) = m + 3 := by omega
      rw [← hdeg]; exact spZetaCoeff_hom _ _ k
  · by_cases hap : a = m + 4
    · subst hap; simp [(d5Hom (m + 3)).zero_mem]
    · apply (d5Hom (m + 3)).smul_mem
      have hdeg : m + 4 - a - 1 + a = m + 3 := by omega
      rw [← hdeg]; exact spZetaCoeff_hom _ _ k

private theorem spPosU_hom {m a : ℕ} (ha : a ≤ m + 4) (j : ℕ) (q : K5Dir) :
    spPosU00 m a j q ∈ d5Hom (m + 3) ∧ spPosU10 m a j q ∈ d5Hom (m + 3) ∧
      spPosU01 m a j q ∈ d5Hom (m + 3) := by
  refine ⟨(d5Hom (m + 3)).neg_mem ((d5Hom (m + 3)).sum_mem fun k _ =>
      (d5Hom (m + 3)).smul_mem _ (spPosP_hom ha k (q 0))),
    (d5Hom (m + 3)).sum_mem fun k _ => (d5Hom (m + 3)).smul_mem _ (spPosP_hom ha k (q 0)),
    (d5Hom (m + 3)).neg_mem ((d5Hom (m + 3)).sum_mem fun k _ => (d5Hom (m + 3)).smul_mem _ ?_)⟩
  apply (d5Hom (m + 3)).sub_mem
  · cases a with
    | zero => simp [(d5Hom (m + 3)).zero_mem]
    | succ a' =>
      apply (d5Hom (m + 3)).smul_mem
      have hdeg : m + 4 - (a' + 1) + (a' + 1 - 1) = m + 3 := by omega
      rw [← hdeg]; exact spZetaCoeff_hom _ _ k
  · by_cases hap : a = m + 4
    · subst hap; simp [(d5Hom (m + 3)).zero_mem]
    · apply (d5Hom (m + 3)).smul_mem
      have hdeg : m + 4 - a - 1 + a = m + 3 := by omega
      rw [← hdeg]; exact spZetaCoeff_hom _ _ k

private theorem spPosU_analytic (m a j : ℕ) (e : Index →₀ ℕ) :
    AnalyticOnNhd ℂ (fun q => (spPosU00 m a j q).coeff e) Set.univ ∧
    AnalyticOnNhd ℂ (fun q => (spPosU10 m a j q).coeff e) Set.univ ∧
    AnalyticOnNhd ℂ (fun q => (spPosU01 m a j q).coeff e) Set.univ := by
  have hq0 (q : K5Dir) : AnalyticAt ℂ (fun w : K5Dir => w 0) q :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : K5Dir →L[ℂ] ℂ).analyticAt q
  have hq1 (q : K5Dir) : AnalyticAt ℂ (fun w : K5Dir => w 1) q :=
    (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : K5Dir →L[ℂ] ℂ).analyticAt q
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_⟩
  · have heq : (fun w : K5Dir => (spPosU00 m a j w).coeff e) =
        fun w => - ∑ k ∈ Finset.Ico (j + 1) (m + 4), w 1 ^ (k - (j + 1)) *
          ((a : ℂ) * (spZetaCoeff (m + 4 - a) (a - 1) k).coeff e -
            (((m + 4 - a : ℕ) : ℂ) * w 0) * (spZetaCoeff (m + 4 - a - 1) a k).coeff e) := by
      funext w
      simp only [spPosU00, spPosP, MvPolynomial.coeff_neg, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_sub, smul_eq_mul]
    rw [heq]
    exact (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hq1 q).pow _).fun_mul (analyticAt_const.fun_sub
        ((analyticAt_const.fun_mul (hq0 q)).fun_mul analyticAt_const))).fun_neg
  · have heq : (fun w : K5Dir => (spPosU10 m a j w).coeff e) =
        fun w => ∑ k ∈ Finset.range (j + 1), w 1 ^ (j + 2 - k) *
          ((a : ℂ) * (spZetaCoeff (m + 4 - a) (a - 1) k).coeff e -
            (((m + 4 - a : ℕ) : ℂ) * w 0) * (spZetaCoeff (m + 4 - a - 1) a k).coeff e) := by
      funext w
      simp only [spPosU10, spPosP, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_sub, smul_eq_mul]
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((hq1 q).pow _).fun_mul (analyticAt_const.fun_sub
        ((analyticAt_const.fun_mul (hq0 q)).fun_mul analyticAt_const))
  · have heq : (fun w : K5Dir => (spPosU01 m a j w).coeff e) =
        fun w => - ∑ k ∈ Finset.Ico (j + 1) (m + 4), w 1 ^ (k - (j + 1)) *
          (((a : ℂ) * w 0) * (spZetaCoeff (m + 4 - a) (a - 1) k).coeff e -
            (((m + 4 - a : ℕ) : ℂ)) * (spZetaCoeff (m + 4 - a - 1) a k).coeff e) := by
      funext w
      simp only [spPosU01, MvPolynomial.coeff_neg, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_sub, smul_eq_mul]
    rw [heq]
    exact (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hq1 q).pow _).fun_mul (((analyticAt_const.fun_mul (hq0 q)).fun_mul analyticAt_const).fun_sub
        analyticAt_const)).fun_neg

private theorem spPosU00_rayD {m a j : ℕ} (ha : a ≤ m + 4) (hj : j ≤ m) (q : K5Dir) :
    wRayD (spFlatRayDir q) (spPosU00 m a j q) =
      (1 / 2 : ℂ) • wTensorValue (spPosMetric m a j) (spFlatRayDir q) := by
  let ϱ := q 0
  let ζ := q 1
  let D1 : D5Poly →ₗ[ℂ] D5Poly := ϱ • d5PD (0, 0) - d5PD (1, 0)
  let D0 : D5Poly →ₗ[ℂ] D5Poly := (-ϱ) • d5PD (0, 1) + d5PD (1, 1)
  have hsplit (P : D5Poly) : wRayD (spFlatRayDir q) P = ζ • D1 P + D0 P := by
    change (∑ idx : Index, spFlatRayDir q idx • d5PD idx P) =
      ζ • (ϱ • d5PD (0, 0) P - d5PD (1, 0) P) + ((-ϱ) • d5PD (0, 1) P + d5PD (1, 1) P)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, spFlatRayDir, smul_sub, smul_smul,
      neg_smul, one_smul, ϱ, ζ]
    rw [mul_comm (q 1) (q 0)]
    abel
  have hD1_D0 (n₁ n₂ l : ℕ) :
      D1 (spZetaCoeff n₁ n₂ l) + D0 (spZetaCoeff n₁ n₂ (l + 1)) = 0 := by
    change (ϱ • d5PD (0, 0) (spZetaCoeff n₁ n₂ l) - d5PD (1, 0) (spZetaCoeff n₁ n₂ l)) +
      ((-ϱ) • d5PD (0, 1) (spZetaCoeff n₁ n₂ (l + 1)) + d5PD (1, 1) (spZetaCoeff n₁ n₂ (l + 1))) = 0
    rw [spZetaCoeff_pderiv_00, spZetaCoeff_pderiv_10, spZetaCoeff_pderiv_01, spZetaCoeff_pderiv_11]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_smul]
    have h1 : (-ϱ * (n₁ : ℂ)) • spZetaCoeff (n₁ - 1) n₂ l =
        -((ϱ * (n₁ : ℂ)) • spZetaCoeff (n₁ - 1) n₂ l) := by rw [← neg_smul]; ring_nf
    rw [h1]; abel
  have hP_rel (l : ℕ) : D1 (spPosP (m + 4) a l ϱ) = -D0 (spPosP (m + 4) a (l + 1) ϱ) := by
    apply eq_neg_of_add_eq_zero_left
    simp only [spPosP, map_sub, map_smul]
    calc (a : ℂ) • D1 (spZetaCoeff (m + 4 - a) (a - 1) l) -
            (((m + 4 - a : ℕ) : ℂ) * ϱ) • D1 (spZetaCoeff (m + 4 - a - 1) a l) +
          ((a : ℂ) • D0 (spZetaCoeff (m + 4 - a) (a - 1) (l + 1)) -
            (((m + 4 - a : ℕ) : ℂ) * ϱ) • D0 (spZetaCoeff (m + 4 - a - 1) a (l + 1)))
        = (a : ℂ) • (D1 (spZetaCoeff (m + 4 - a) (a - 1) l) +
            D0 (spZetaCoeff (m + 4 - a) (a - 1) (l + 1))) -
          (((m + 4 - a : ℕ) : ℂ) * ϱ) • (D1 (spZetaCoeff (m + 4 - a - 1) a l) +
            D0 (spZetaCoeff (m + 4 - a - 1) a (l + 1))) := by
            rw [smul_add, smul_add]; abel
      _ = 0 := by rw [hD1_D0, hD1_D0, smul_zero, smul_zero, sub_self]
  have hP_top : spPosP (m + 4) a (m + 4) ϱ = 0 := by
    unfold spPosP
    have h1 : (a : ℂ) • spZetaCoeff (m + 4 - a) (a - 1) (m + 4) = 0 := by
      cases a with
      | zero => simp
      | succ a' =>
        rw [spZetaCoeff_eq_zero_of_lt (by omega : m + 4 - (a' + 1) + (a' + 1 - 1) < m + 4),
          smul_zero]
    have h2 : (((m + 4 - a : ℕ) : ℂ) * ϱ) • spZetaCoeff (m + 4 - a - 1) a (m + 4) = 0 := by
      by_cases hap : a = m + 4
      · subst hap; simp
      · rw [spZetaCoeff_eq_zero_of_lt (by omega : m + 4 - a - 1 + a < m + 4), smul_zero]
    rw [h1, h2, sub_self]
  let T : ℕ → D5Poly := fun l => (ζ ^ (l - (j + 1))) • D0 (spPosP (m + 4) a l ϱ)
  have htel : wRayD (spFlatRayDir q) (spPosU00 m a j q) = D1 (spPosP (m + 4) a j ϱ) := by
    unfold spPosU00
    rw [map_neg, map_sum]
    have hterm : ∀ k ∈ Finset.Ico (j + 1) (m + 4),
        wRayD (spFlatRayDir q) ((ζ ^ (k - (j + 1))) • spPosP (m + 4) a k ϱ) =
          T k - T (k + 1) := by
      intro k hk
      have hk_ge : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [sp_wRayD_smul, hsplit, hP_rel k, smul_add, smul_neg, smul_neg, smul_smul, ← pow_succ]
      have hexp : k - (j + 1) + 1 = k + 1 - (j + 1) := by omega
      rw [hexp]
      dsimp only [T]; abel
    rw [Finset.sum_congr rfl hterm]
    have hsum_tel : ∀ n : ℕ, ∑ k ∈ Finset.Ico (j + 1) (j + 1 + n), (T k - T (k + 1)) =
        T (j + 1) - T (j + 1 + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show j + 1 + (n + 1) = (j + 1 + n) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : j + 1 ≤ j + 1 + n), ih]
        abel
    have htop_eq : m + 4 = j + 1 + (m + 3 - j) := by omega
    rw [htop_eq, hsum_tel (m + 3 - j), ← htop_eq]
    have hTend : T (m + 4) = 0 := by dsimp only [T]; rw [hP_top, map_zero, smul_zero]
    rw [hTend, sub_zero, show T (j + 1) = D0 (spPosP (m + 4) a (j + 1) ϱ) by
      dsimp only [T]; simp, ← hP_rel j]
  rw [htel]
  -- Evaluate `D1 (spPosP (m + 4) a j ϱ)` and match `(1/2) • wTensorValue (spPosMetric m a j) k`
  have hD1_val : D1 (spPosP (m + 4) a j ϱ) =
      -((ϱ ^ 2) • d5PD (0, 0) (d5PD (0, 0) (spZetaCoeff (m + 4 - a) a j))) +
      (2 * ϱ) • d5PD (0, 0) (d5PD (1, 0) (spZetaCoeff (m + 4 - a) a j)) -
      d5PD (1, 0) (d5PD (1, 0) (spZetaCoeff (m + 4 - a) a j)) := by
    change ϱ • d5PD (0, 0) (spPosP (m + 4) a j ϱ) - d5PD (1, 0) (spPosP (m + 4) a j ϱ) = _
    simp only [spPosP, map_sub, map_smul, spZetaCoeff_pderiv_00, spZetaCoeff_pderiv_10,
      smul_sub, smul_smul]
    have h00 : ϱ * (((m + 4 - a : ℕ) : ℂ) * ϱ * ((m + 4 - a - 1 : ℕ) : ℂ)) =
        ϱ ^ 2 * (((m + 4 - a : ℕ) : ℂ) * ((m + 4 - a - 1 : ℕ) : ℂ)) := by ring
    have h01 : ϱ * ((a : ℂ) * ((m + 4 - a : ℕ) : ℂ)) +
        (((m + 4 - a : ℕ) : ℂ) * ϱ * (a : ℂ)) =
        2 * ϱ * ((a : ℂ) * ((m + 4 - a : ℕ) : ℂ)) := by ring
    rw [h00, ← h01, add_smul]
    abel
  rw [hD1_val]
  unfold wTensorValue spPosMetric spWaveTensor
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, spFlatRayDir, zero_ne_one, and_false,
    false_and, and_self, ↓reduceIte, smul_zero, add_zero, zero_add, smul_add, smul_smul,
    sp_pderiv_comm (1, 0) (0, 0)]
  have h1 : (1 / 2 : ℂ) * (-ϱ * -ϱ * -2) = -(ϱ ^ 2) := by ring
  have h2 : (1 / 2 : ℂ) * (-ϱ * 1 * -2) + (1 / 2 : ℂ) * (1 * -ϱ * -2) = 2 * ϱ := by ring
  have h3 : (1 / 2 : ℂ) * (1 * 1 * -2) = -1 := by ring
  rw [h1, h3, neg_smul, neg_smul, one_smul]
  have h2s : ((1 / 2 : ℂ) * (-ϱ * 1 * -2)) • d5PD (0, 0) (d5PD (1, 0) (spZetaCoeff (m + 4 - a) a j)) +
      ((1 / 2 : ℂ) * (1 * -ϱ * -2)) • d5PD (0, 0) (d5PD (1, 0) (spZetaCoeff (m + 4 - a) a j)) =
      (2 * ϱ) • d5PD (0, 0) (d5PD (1, 0) (spZetaCoeff (m + 4 - a) a j)) := by
    rw [← add_smul, h2]
  rw [← h2s]
  abel

private theorem spPosU_glue_kap (m a j : ℕ) (x : MPt) (ϱ ζ : ℂ) (hϱ : ϱ ≠ 0) :
    ϱ * MvPolynomial.eval x (spPosU01 m a j ![ϱ⁻¹, ζ]) -
      MvPolynomial.eval x (spPosU00 m a j ![ϱ, ζ]) = 0 := by
  unfold spPosU01 spPosU00 spPosP
  simp only [map_neg, map_sum, MvPolynomial.smul_eval, map_sub, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, Finset.mul_sum]
  rw [sub_neg_eq_add, neg_add_eq_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hϱ]

private theorem spPosU_glue_pi {m a j : ℕ} (ha : a ≤ m + 4) (hj : j ≤ m)
    (x : MPt) (ϱ ζ : ℂ) (hζ : ζ ≠ 0) :
    let w : P9Pt := ![x (0, 0) + ζ * x (0, 1), x (1, 0) + ζ * x (1, 1), ϱ,
      -(x (0, 1) + ϱ * x (1, 1)), ζ]
    ζ * MvPolynomial.eval x (spPosU10 m a j ![ϱ, ζ⁻¹]) -
      MvPolynomial.eval x (spPosU00 m a j ![ϱ, ζ]) =
      p9PosLift (fun y => cechNormalMonomial (m + 4) a j (![y 0, y 1], y 2)) w := by
  intro w
  have hlift : p9PosLift (fun y => cechNormalMonomial (m + 4) a j (![y 0, y 1], y 2)) w =
      ((a : ℂ) * (x (0, 0) + ζ * x (0, 1)) ^ (m + 4 - a) * (x (1, 0) + ζ * x (1, 1)) ^ (a - 1) -
       (((m + 4 - a : ℕ) : ℂ) * ϱ) * (x (0, 0) + ζ * x (0, 1)) ^ (m + 4 - a - 1) *
         (x (1, 0) + ζ * x (1, 1)) ^ a) * ζ ^ (-(j : ℤ) - 1) := by
    let F : P9Base → ℂ := fun y => y 0 ^ (m + 4 - a) * y 1 ^ a * y 2 ^ (-(j : ℤ) - 1)
    have hFeq : (fun y : P9Base => cechNormalMonomial (m + 4) a j (![y 0, y 1], y 2)) = F := by
      funext y; simp [cechNormalMonomial, cechFiberMonomial, F]
    have hbase : ∀ (idx : Fin 3) (y : P9Base),
        HasFDerivAt (fun u : P9Base => u idx) (ContinuousLinearMap.proj (R := ℂ) idx) y :=
      fun idx y => (ContinuousLinearMap.proj (R := ℂ) idx : P9Base →L[ℂ] ℂ).hasFDerivAt
    have h0 : HasFDerivAt (fun u : P9Base => u 0 ^ (m + 4 - a))
        ((((m + 4 - a : ℕ) : ℂ) * (p9PosChart w 0) ^ (m + 4 - a - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : P9Base →L[ℂ] ℂ)) (p9PosChart w) := by
      simpa [smul_smul] using (hbase 0 (p9PosChart w)).pow (m + 4 - a)
    have h1 : HasFDerivAt (fun u : P9Base => u 1 ^ a)
        (((a : ℂ) * (p9PosChart w 1) ^ (a - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3) : P9Base →L[ℂ] ℂ)) (p9PosChart w) := by
      simpa [smul_smul] using (hbase 1 (p9PosChart w)).pow a
    have h2z : p9PosChart w 2 ≠ 0 := by simpa [p9PosChart, w] using hζ
    have h2 : HasFDerivAt (fun u : P9Base => u 2 ^ (-(j : ℤ) - 1))
        ((((-(j : ℤ) - 1 : ℤ) : ℂ) * (p9PosChart w 2) ^ (-(j : ℤ) - 1 - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ)) (p9PosChart w) := by
      have hz := (hasDerivAt_zpow (-(j : ℤ) - 1) (p9PosChart w 2) (Or.inl h2z)).hasFDerivAt
      have hc := hz.comp (p9PosChart w) (hbase 2 (p9PosChart w))
      have heq : (ContinuousLinearMap.toSpanSingleton ℂ
          (((-(j : ℤ) - 1 : ℤ) : ℂ) * (p9PosChart w 2) ^ (-(j : ℤ) - 1 - 1))).comp
          (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ) =
          ((((-(j : ℤ) - 1 : ℤ) : ℂ) * (p9PosChart w 2) ^ (-(j : ℤ) - 1 - 1)) •
            (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ)) := by
        ext v; simp [mul_comm]
      rw [heq] at hc
      exact hc
    have hdF := (h0.fun_mul h1).fun_mul h2
    unfold p9PosLift p9BaseD
    rw [hFeq, hdF.fderiv]
    simp [p9PosChart, w]
    ring
  rw [hlift]
  have hsum_all :
      (a : ℂ) * (x (0, 0) + ζ * x (0, 1)) ^ (m + 4 - a) * (x (1, 0) + ζ * x (1, 1)) ^ (a - 1) -
        (((m + 4 - a : ℕ) : ℂ) * ϱ) * (x (0, 0) + ζ * x (0, 1)) ^ (m + 4 - a - 1) *
          (x (1, 0) + ζ * x (1, 1)) ^ a =
      ∑ k ∈ Finset.range (m + 4), MvPolynomial.eval x (spPosP (m + 4) a k ϱ) * ζ ^ k := by
    have hA : (a : ℂ) * (x (0, 0) + ζ * x (0, 1)) ^ (m + 4 - a) * (x (1, 0) + ζ * x (1, 1)) ^ (a - 1) =
        ∑ k ∈ Finset.range (m + 4), (a : ℂ) * MvPolynomial.eval x (spZetaCoeff (m + 4 - a) (a - 1) k) * ζ ^ k := by
      cases a with
      | zero => simp
      | succ a' =>
        have hdeg : m + 4 - (a' + 1) + (a' + 1 - 1) + 1 = m + 4 := by omega
        rw [mul_assoc, spZetaCoeff_eval_sum, hdeg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    have hB : (((m + 4 - a : ℕ) : ℂ) * ϱ) * (x (0, 0) + ζ * x (0, 1)) ^ (m + 4 - a - 1) *
          (x (1, 0) + ζ * x (1, 1)) ^ a =
        ∑ k ∈ Finset.range (m + 4), (((m + 4 - a : ℕ) : ℂ) * ϱ) *
          MvPolynomial.eval x (spZetaCoeff (m + 4 - a - 1) a k) * ζ ^ k := by
      by_cases hap : a = m + 4
      · subst hap; simp
      · have hdeg : m + 4 - a - 1 + a + 1 = m + 4 := by omega
        rw [mul_assoc, spZetaCoeff_eval_sum, hdeg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [spPosP, map_sub, MvPolynomial.smul_eval]; ring
  rw [hsum_all, Finset.sum_mul,
    ← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ m + 4)]
  unfold spPosU10 spPosU00
  simp only [map_neg, map_sum, MvPolynomial.smul_eval, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_neg_eq_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : ζ * (ζ⁻¹ ^ (j + 2 - k)) = ζ ^ k * ζ ^ (-(j : ℤ) - 1) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ hζ, ← zpow_one_add₀ hζ]
      congr 1; omega
    calc ζ * (ζ⁻¹ ^ (j + 2 - k) * MvPolynomial.eval x (spPosP (m + 4) a k ϱ))
        = (ζ * ζ⁻¹ ^ (j + 2 - k)) * MvPolynomial.eval x (spPosP (m + 4) a k ϱ) := by ring
      _ = MvPolynomial.eval x (spPosP (m + 4) a k ϱ) * ζ ^ k * ζ ^ (-(j : ℤ) - 1) := by
          rw [hpow]; ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ge : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : ζ ^ (k - (j + 1)) = ζ ^ k * ζ ^ (-(j : ℤ) - 1) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hζ]
      congr 1; omega
    rw [hpow]; ring

/-! ## Part 5: Negative chirality via `Prod.swap` automorphism -/

private def spSwapPoly : D5Poly →ₐ[ℂ] D5Poly := MvPolynomial.rename Prod.swap

private theorem spSwapPoly_hom {k : ℕ} {P : D5Poly} (hP : P ∈ d5Hom k) :
    spSwapPoly P ∈ d5Hom k := by
  intro d hd
  have h1 : P.IsHomogeneous k := hP
  have hinv : Finsupp.mapDomain Prod.swap (Finsupp.mapDomain Prod.swap d) = d := by
    rw [← Finsupp.mapDomain_comp,
      show Prod.swap ∘ Prod.swap = (id : Index → Index) from funext fun ⟨_, _⟩ => rfl,
      Finsupp.mapDomain_id]
  have hcoeff : (spSwapPoly P).coeff d = P.coeff (Finsupp.mapDomain Prod.swap d) := by
    conv_lhs => rw [← hinv]
    exact MvPolynomial.coeff_rename_mapDomain Prod.swap Prod.swap_injective P _
  rw [hcoeff] at hd
  have hdeg : Finsupp.weight (1 : Index → ℕ) (Finsupp.mapDomain Prod.swap d) = k := h1 hd
  have hwt_swap : ∀ e : Index →₀ ℕ,
      Finsupp.weight (1 : Index → ℕ) (Finsupp.mapDomain Prod.swap e) =
        Finsupp.weight (1 : Index → ℕ) e := fun e => by
    induction e using Finsupp.induction with
    | zero => simp
    | single_add a n f _ _ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add, ih]
      simp [Finsupp.weight_apply]
  rw [← hwt_swap d]
  exact hdeg

private theorem spSwapPoly_pderiv (c : Index) (P : D5Poly) :
    d5PD c (spSwapPoly P) = spSwapPoly (d5PD c.swap P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [spSwapPoly, d5PD]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p b ihp =>
    unfold spSwapPoly d5PD
    rw [map_mul, MvPolynomial.rename_X]
    change MvPolynomial.pderiv c (MvPolynomial.rename Prod.swap p * MvPolynomial.X b.swap) =
      MvPolynomial.rename Prod.swap (MvPolynomial.pderiv c.swap (p * MvPolynomial.X b))
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    have h1 : MvPolynomial.pderiv c (MvPolynomial.rename Prod.swap p) =
        MvPolynomial.rename Prod.swap (MvPolynomial.pderiv c.swap p) := ihp
    rw [h1]
    have hiff : b.swap = c ↔ b = c.swap := by
      rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩; simp [Prod.swap, and_comm]
    by_cases h : b = c.swap
    · simp [h]
    · have h' : b.swap ≠ c := fun hh => h (hiff.mp hh)
      simp [h, h']

private theorem spSwapPoly_iterPD (l : List Index) (P : D5Poly) :
    d5IterPD l (spSwapPoly P) = spSwapPoly (d5IterPD (l.map Prod.swap) P) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [d5IterPD, List.foldr_cons, List.map_cons] at ih ⊢
    rw [ih]
    exact spSwapPoly_pderiv a _

private theorem spSwapPoly_constCoeff (P : D5Poly) :
    MvPolynomial.constantCoeff (spSwapPoly P) = MvPolynomial.constantCoeff P := by
  unfold spSwapPoly
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq]
  simpa using MvPolynomial.coeff_rename_mapDomain Prod.swap Prod.swap_injective P 0

private theorem spSwapPoly_eval (x : MPt) (P : D5Poly) :
    MvPolynomial.eval x (spSwapPoly P) = MvPolynomial.eval (x ∘ Prod.swap) P := by
  exact MvPolynomial.eval_rename Prod.swap x P

private def spSwapTensor (H : D5Tensor) : D5Tensor :=
  fun a b => spSwapPoly (H a.swap b.swap)

private theorem spSwapTensor_mem {k : ℕ} {H : D5Tensor} (hH : H ∈ d5SymTF k) :
    spSwapTensor H ∈ d5SymTF k := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (Submodule.mem_iInf _).mpr fun a => (Submodule.mem_iInf _).mpr fun b => ?_
    exact spSwapPoly_hom (Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hH.1.1 a.swap) b.swap))
  · refine (Submodule.mem_iInf _).mpr fun a => (Submodule.mem_iInf _).mpr fun b => ?_
    change spSwapPoly (H a.swap b.swap) - spSwapPoly (H b.swap a.swap) = 0
    have hs : H a.swap b.swap = H b.swap a.swap :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hH.1.2 a.swap) b.swap))
    rw [hs, sub_self]
  · change (∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • spSwapPoly (H a.swap b.swap)) = 0
    have htr : (∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • H a b) = 0 := hH.2
    have hswap : (∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • spSwapPoly (H a.swap b.swap)) =
        spSwapPoly (∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • H a b) := by
      rw [map_sum, ← sp_sum_swap]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, ← sp_sum_swap]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, Prod.swap_swap, Prod.swap_swap]
      have hm : FixedTangent.metricInverse a.swap b.swap = FixedTangent.metricInverse a b := by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp [FixedTangent.metricInverse, mul_comm]
      rw [hm]
    rw [hswap, htr, map_zero]

private theorem spSwapTensor_linRicci (H : D5Tensor) (b c : Index) :
    d5LinRicci (spSwapTensor H) b c = spSwapPoly (d5LinRicci H b.swap c.swap) := by
  change (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d •
    (1 / 2 : ℂ) • (d5PD a (d5PD c (spSwapPoly (H b.swap d.swap))) +
      d5PD b (d5PD d (spSwapPoly (H a.swap c.swap))) -
      d5PD a (d5PD d (spSwapPoly (H b.swap c.swap))) -
      d5PD b (d5PD c (spSwapPoly (H a.swap d.swap))))) =
    spSwapPoly (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d •
      (1 / 2 : ℂ) • (d5PD a (d5PD c.swap (H b.swap d)) +
        d5PD b.swap (d5PD d (H a c.swap)) -
        d5PD a (d5PD d (H b.swap c.swap)) -
        d5PD b.swap (d5PD c.swap (H a d))))
  rw [map_sum, ← sp_sum_swap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, ← sp_sum_swap]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hm : FixedTangent.metricInverse a.swap d.swap = FixedTangent.metricInverse a d := by
    rcases a with ⟨a1, a2⟩; rcases d with ⟨d1, d2⟩
    simp [FixedTangent.metricInverse, mul_comm]
  simp only [spSwapPoly_pderiv, map_smul, map_add, map_sub, Prod.swap_swap, hm]

private theorem spSwapTensor_linWeyl {H : D5Tensor} (hRic : d5LinRicci H = 0)
    (a b c d : Index) :
    d5LinWeyl (spSwapTensor H) a b c d =
      spSwapPoly (d5LinWeyl H a.swap b.swap c.swap d.swap) := by
  have hRicS : d5LinRicci (spSwapTensor H) = 0 := by
    funext b' c'; rw [spSwapTensor_linRicci, hRic]; exact map_zero _
  have hS1 : d5Schouten H = 0 := by unfold d5Schouten; simp [hRic]
  have hS2 : d5Schouten (spSwapTensor H) = 0 := by unfold d5Schouten; simp [hRicS]
  change d5LinRiemann (spSwapTensor H) a b c d - d5KN (d5Schouten (spSwapTensor H)) a b c d =
    spSwapPoly (d5LinRiemann H a.swap b.swap c.swap d.swap - d5KN (d5Schouten H) a.swap b.swap c.swap d.swap)
  rw [hS1, hS2, map_zero]
  change d5LinRiemann (spSwapTensor H) a b c d - 0 = spSwapPoly (d5LinRiemann H a.swap b.swap c.swap d.swap - 0)
  rw [sub_zero, sub_zero]
  change (1 / 2 : ℂ) • (d5PD a (d5PD c (spSwapPoly (H b.swap d.swap))) +
      d5PD b (d5PD d (spSwapPoly (H a.swap c.swap))) -
      d5PD a (d5PD d (spSwapPoly (H b.swap c.swap))) -
      d5PD b (d5PD c (spSwapPoly (H a.swap d.swap)))) =
    spSwapPoly ((1 / 2 : ℂ) • (d5PD a.swap (d5PD c.swap (H b.swap d.swap)) +
      d5PD b.swap (d5PD d.swap (H a.swap c.swap)) -
      d5PD a.swap (d5PD d.swap (H b.swap c.swap)) -
      d5PD b.swap (d5PD c.swap (H a.swap d.swap))))
  simp only [spSwapPoly_pderiv, map_smul, map_add, map_sub]

private theorem spSwapTensor_record {m : ℕ} {H : D5Tensor} (hRic : d5LinRicci H = 0) :
    (∀ a' j', residuePlusComp m (d5RecordFun m (spSwapTensor H)).1 a' j' =
      residueMinusComp m (d5RecordFun m H).2 j' a') ∧
    (∀ a' j', residueMinusComp m (d5RecordFun m (spSwapTensor H)).2 a' j' =
      residuePlusComp m (d5RecordFun m H).1 j' a') := by
  have hJ : ∀ v a b c d, d5RecordJet m (spSwapTensor H) v a b c d =
      d5RecordJet m H (Prod.swap ∘ v) a.swap b.swap c.swap d.swap := by
    intro v a b c d
    change MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl (spSwapTensor H) a b c d)) =
      MvPolynomial.constantCoeff (d5IterPD (List.ofFn (Prod.swap ∘ v))
        (d5LinWeyl H a.swap b.swap c.swap d.swap))
    rw [spSwapTensor_linWeyl hRic, spSwapPoly_iterPD, spSwapPoly_constCoeff, List.map_ofFn]
  have hp_eq : HighestCurvature.plusArray (d5RecordJet m (spSwapTensor H)) =
      HighestCurvature.minusArray (d5RecordJet m H) := by
    funext u p
    unfold HighestCurvature.plusArray HighestCurvature.minusArray
      OrderZeroCurvature.readPlus OrderZeroCurvature.readMinus
    simp_rw [hJ]
    rfl
  have hm_eq : HighestCurvature.minusArray (d5RecordJet m (spSwapTensor H)) =
      HighestCurvature.plusArray (d5RecordJet m H) := by
    funext u p
    unfold HighestCurvature.plusArray HighestCurvature.minusArray
      OrderZeroCurvature.readPlus OrderZeroCurvature.readMinus
    simp_rw [hJ]
    rfl
  constructor
  · intro a' j'
    unfold residuePlusComp residueMinusComp
    by_cases h : a' ≤ m + 4 ∧ j' ≤ m
    · simp only [h.1, h.2, and_self, ↓reduceDIte]
      change Spinor.mixedComponent ℂ (m + 4) m ⟨a', _⟩ ⟨j', _⟩
        (HighestCurvature.plusInput (TensorCurvature.components (TensorCurvature.tensor (d5RecordJet m (spSwapTensor H))))) =
        Spinor.mixedComponent ℂ m (m + 4) ⟨j', _⟩ ⟨a', _⟩
          (HighestCurvature.minusInput (TensorCurvature.components (TensorCurvature.tensor (d5RecordJet m H))))
      rw [TensorCurvature.components_tensor, TensorCurvature.components_tensor]
      rw [← Spinor.mixedComponent_comm ℂ m (m + 4)]
      unfold HighestCurvature.plusInput HighestCurvature.minusInput
        HighestSpinor.minusProjection HighestSpinor.plusProjection HighestSpinor.inputOf
      rw [LinearEquiv.apply_symm_apply, hp_eq]
    · have h' : ¬ (j' ≤ m ∧ a' ≤ m + 4) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  · intro a' j'
    unfold residuePlusComp residueMinusComp
    by_cases h : a' ≤ m ∧ j' ≤ m + 4
    · simp only [h.1, h.2, and_self, ↓reduceDIte]
      change Spinor.mixedComponent ℂ m (m + 4) ⟨a', _⟩ ⟨j', _⟩
        (HighestCurvature.minusInput (TensorCurvature.components (TensorCurvature.tensor (d5RecordJet m (spSwapTensor H))))) =
        Spinor.mixedComponent ℂ (m + 4) m ⟨j', _⟩ ⟨a', _⟩
          (HighestCurvature.plusInput (TensorCurvature.components (TensorCurvature.tensor (d5RecordJet m H))))
      rw [TensorCurvature.components_tensor, TensorCurvature.components_tensor]
      rw [← Spinor.mixedComponent_comm ℂ m (m + 4)]
      unfold HighestCurvature.plusInput HighestCurvature.minusInput
        HighestSpinor.minusProjection HighestSpinor.plusProjection HighestSpinor.inputOf
      rw [LinearEquiv.apply_symm_apply, hm_eq]
    · have h' : ¬ (j' ≤ m + 4 ∧ a' ≤ m) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']

private def spNegMetric (m a j : ℕ) : D5Tensor :=
  ((-1 : ℂ) ^ m) • spSwapTensor (spPosMetric m j a)

private def spNegU00 (m a j : ℕ) (q : K5Dir) : D5Poly :=
  ((-1 : ℂ) ^ m) • spSwapPoly (spPosU00 m j a ![q 1, q 0])

private def spNegU10 (m a j : ℕ) (q : K5Dir) : D5Poly :=
  ((-1 : ℂ) ^ m) • spSwapPoly (spPosU01 m j a ![q 1, q 0])

private def spNegU01 (m a j : ℕ) (q : K5Dir) : D5Poly :=
  ((-1 : ℂ) ^ m) • spSwapPoly (spPosU10 m j a ![q 1, q 0])

private theorem spNegU00_rayD {m a j : ℕ} (ha : a ≤ m) (hj : j ≤ m + 4) (q : K5Dir) :
    wRayD (spFlatRayDir q) (spNegU00 m a j q) =
      (1 / 2 : ℂ) • wTensorValue (spNegMetric m a j) (spFlatRayDir q) := by
  have hk_swap : ∀ c : Index, spFlatRayDir q c.swap = spFlatRayDir ![q 1, q 0] c := fun ⟨c1, c2⟩ => by
    fin_cases c1 <;> fin_cases c2 <;> simp [spFlatRayDir, mul_comm]
  have hw_swap (P : D5Poly) :
      wRayD (spFlatRayDir q) (spSwapPoly P) = spSwapPoly (wRayD (spFlatRayDir ![q 1, q 0]) P) := by
    change (∑ c : Index, spFlatRayDir q c • d5PD c (spSwapPoly P)) =
      spSwapPoly (∑ c : Index, spFlatRayDir ![q 1, q 0] c • d5PD c P)
    rw [map_sum, ← sp_sum_swap]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, spSwapPoly_pderiv, Prod.swap_swap, hk_swap c]
  unfold spNegU00
  rw [sp_wRayD_smul, hw_swap, spPosU00_rayD hj ha ![q 1, q 0], map_smul]
  unfold wTensorValue spNegMetric spSwapTensor
  simp only [Pi.smul_apply, smul_smul, map_sum, map_smul]
  rw [Finset.smul_sum, Finset.smul_sum, ← sp_sum_swap (f := fun c => _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← sp_sum_swap (f := fun d => _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [smul_smul]
  rw [← hk_swap c.swap, ← hk_swap d.swap, Prod.swap_swap, Prod.swap_swap]
  congr 1; ring

private theorem spNegU_glue_pi (m a j : ℕ) (x : MPt) (ϱ ζ : ℂ) (hζ : ζ ≠ 0) :
    ζ * MvPolynomial.eval x (spNegU10 m a j ![ϱ, ζ⁻¹]) -
      MvPolynomial.eval x (spNegU00 m a j ![ϱ, ζ]) = 0 := by
  unfold spNegU10 spNegU00
  simp only [MvPolynomial.smul_eval, spSwapPoly_eval, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := spPosU_glue_kap m j a (x ∘ Prod.swap) ζ ϱ hζ
  linear_combination ((-1 : ℂ) ^ m) * h

private theorem spNegU_glue_kap {m a j : ℕ} (ha : a ≤ m) (hj : j ≤ m + 4)
    (x : MPt) (ϱ ζ : ℂ) (hϱ : ϱ ≠ 0) :
    let w : P9Pt := ![x (0, 0) + ζ * x (0, 1), x (1, 0) + ζ * x (1, 1), ϱ,
      -(x (0, 1) + ϱ * x (1, 1)), ζ]
    ϱ * MvPolynomial.eval x (spNegU01 m a j ![ϱ⁻¹, ζ]) -
      MvPolynomial.eval x (spNegU00 m a j ![ϱ, ζ]) =
      p9NegLift (fun y => cechNormalMonomial (m + 4) j a (![y 0, y 1], y 2)) w := by
  intro w
  unfold spNegU01 spNegU00
  simp only [MvPolynomial.smul_eval, spSwapPoly_eval, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpos := spPosU_glue_pi hj ha (x ∘ Prod.swap) ζ ϱ hϱ
  have hmul : ϱ * (((-1 : ℂ) ^ m) * MvPolynomial.eval (x ∘ Prod.swap) (spPosU10 m j a ![ζ, ϱ⁻¹])) -
      ((-1 : ℂ) ^ m) * MvPolynomial.eval (x ∘ Prod.swap) (spPosU00 m j a ![ζ, ϱ]) =
      ((-1 : ℂ) ^ m) * (ϱ * MvPolynomial.eval (x ∘ Prod.swap) (spPosU10 m j a ![ζ, ϱ⁻¹]) -
        MvPolynomial.eval (x ∘ Prod.swap) (spPosU00 m j a ![ζ, ϱ])) := by ring
  rw [hmul, hpos]
  -- Compare `(-1)^m * p9PosLift M w_swap` with `p9NegLift M w`!
  let F : P9Base → ℂ := fun y => y 0 ^ (m + 4 - j) * y 1 ^ j * y 2 ^ (-(a : ℤ) - 1)
  have hFeq : (fun y : P9Base => cechNormalMonomial (m + 4) j a (![y 0, y 1], y 2)) = F := by
    funext y; simp [cechNormalMonomial, cechFiberMonomial, F]
  have hdF : ∀ (y : P9Base), y 2 ≠ 0 →
      p9BaseD 0 F y = ((m + 4 - j : ℕ) : ℂ) * y 0 ^ (m + 4 - j - 1) * y 1 ^ j * y 2 ^ (-(a : ℤ) - 1) ∧
      p9BaseD 1 F y = (j : ℂ) * y 0 ^ (m + 4 - j) * y 1 ^ (j - 1) * y 2 ^ (-(a : ℤ) - 1) := by
    intro y hy2
    have hbase (idx : Fin 3) : HasFDerivAt (fun u : P9Base => u idx)
        (ContinuousLinearMap.proj (R := ℂ) idx) y :=
      (ContinuousLinearMap.proj (R := ℂ) idx : P9Base →L[ℂ] ℂ).hasFDerivAt
    have h0 : HasFDerivAt (fun u : P9Base => u 0 ^ (m + 4 - j))
        ((((m + 4 - j : ℕ) : ℂ) * y 0 ^ (m + 4 - j - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : P9Base →L[ℂ] ℂ)) y := by
      simpa [smul_smul] using (hbase 0).pow (m + 4 - j)
    have h1 : HasFDerivAt (fun u : P9Base => u 1 ^ j)
        (((j : ℂ) * y 1 ^ (j - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3) : P9Base →L[ℂ] ℂ)) y := by
      simpa [smul_smul] using (hbase 1).pow j
    have h2 : HasFDerivAt (fun u : P9Base => u 2 ^ (-(a : ℤ) - 1))
        ((((-(a : ℤ) - 1 : ℤ) : ℂ) * y 2 ^ (-(a : ℤ) - 1 - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ)) y := by
      have hz := (hasDerivAt_zpow (-(a : ℤ) - 1) (y 2) (Or.inl hy2)).hasFDerivAt
      have hc := hz.comp y (hbase 2)
      have heq : (ContinuousLinearMap.toSpanSingleton ℂ
          (((-(a : ℤ) - 1 : ℤ) : ℂ) * y 2 ^ (-(a : ℤ) - 1 - 1))).comp
          (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ) =
          ((((-(a : ℤ) - 1 : ℤ) : ℂ) * y 2 ^ (-(a : ℤ) - 1 - 1)) •
            (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ)) := by
        ext v; simp [mul_comm]
      rw [heq] at hc
      exact hc
    have htot := (h0.fun_mul h1).fun_mul h2
    constructor
    · unfold p9BaseD; rw [htot.fderiv]
      simp; ring
    · unfold p9BaseD; rw [htot.fderiv]
      simp; ring
  let wS : P9Pt := ![(x ∘ Prod.swap) (0, 0) + ϱ * (x ∘ Prod.swap) (0, 1),
    (x ∘ Prod.swap) (1, 0) + ϱ * (x ∘ Prod.swap) (1, 1), ζ,
    -((x ∘ Prod.swap) (0, 1) + ζ * (x ∘ Prod.swap) (1, 1)), ϱ]
  have hneg_c : p9NegChart w = ![-(p9PosChart wS 0), -(p9PosChart wS 1), ϱ] := by
    funext d; fin_cases d <;> dsimp [p9NegChart, p9PosChart, w, wS]; ring
  have hpos_2 : p9PosChart wS 2 = ϱ := rfl
  have hneg_2 : p9NegChart w 2 = ϱ := rfl
  obtain ⟨hdS0, hdS1⟩ := hdF (p9PosChart wS) (by rwa [hpos_2])
  obtain ⟨hdN0, hdN1⟩ := hdF (p9NegChart w) (by rwa [hneg_2])
  unfold p9PosLift p9NegLift
  rw [hFeq, hdS0, hdS1, hdN0, hdN1, hneg_c, hpos_2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, w, wS]
  have hsign1 : ∀ u v : ℂ, (j : ℂ) * (-u) ^ (m + 4 - j) * (-v) ^ (j - 1) =
      -((-1 : ℂ) ^ m) * ((j : ℂ) * u ^ (m + 4 - j) * v ^ (j - 1)) := by
    intro u v
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.add_sub_cancel]
      rw [neg_pow u, neg_pow v]
      have hexp : m + 4 - (j' + 1) + j' = m + 3 := by omega
      calc ((j' + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (m + 4 - (j' + 1)) * u ^ (m + 4 - (j' + 1))) *
            ((-1 : ℂ) ^ j' * v ^ j')
          = (-1 : ℂ) ^ (m + 4 - (j' + 1) + j') *
              (((j' + 1 : ℕ) : ℂ) * u ^ (m + 4 - (j' + 1)) * v ^ j') := by
            rw [pow_add]; ring
        _ = -((-1 : ℂ) ^ m) * (((j' + 1 : ℕ) : ℂ) * u ^ (m + 4 - (j' + 1)) * v ^ j') := by
            rw [hexp, pow_add]; norm_num
  have hsign0 : ∀ u v : ℂ, (((m + 4 - j : ℕ) : ℂ)) * (-u) ^ (m + 4 - j - 1) * (-v) ^ j =
      -((-1 : ℂ) ^ m) * ((((m + 4 - j : ℕ) : ℂ)) * u ^ (m + 4 - j - 1) * v ^ j) := by
    intro u v
    by_cases hjm : j = m + 4
    · subst hjm; simp
    · rw [neg_pow u, neg_pow v]
      have hexp : m + 4 - j - 1 + j = m + 3 := by omega
      calc (((m + 4 - j : ℕ) : ℂ)) * ((-1 : ℂ) ^ (m + 4 - j - 1) * u ^ (m + 4 - j - 1)) *
            ((-1 : ℂ) ^ j * v ^ j)
          = (-1 : ℂ) ^ (m + 4 - j - 1 + j) *
              ((((m + 4 - j : ℕ) : ℂ)) * u ^ (m + 4 - j - 1) * v ^ j) := by
            rw [pow_add]; ring
        _ = -((-1 : ℂ) ^ m) * ((((m + 4 - j : ℕ) : ℂ)) * u ^ (m + 4 - j - 1) * v ^ j) := by
            rw [hexp, pow_add]; norm_num
  have hw4 : (![x (0, 0) + ζ * x (0, 1), x (1, 0) + ζ * x (1, 1), ϱ,
      -(x (0, 1) + ϱ * x (1, 1)), ζ] : P9Pt) 4 = ζ := rfl
  rw [hw4, hsign1, hsign0]
  ring

/-! ## Part 6: Power-series Taylor extraction and termwise `p9PosLift`/`p9NegLift` -/

private theorem sp_ampTaylorCoeff_zero_fun [FT13SeedPrimCtx] (d : ℕ) :
    ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) d = 0 := by
  have h1 := C_6_jet_coeff_trunc_formula d (fun _ : ℂ => (0 : ℂ)) d
  have h0 : jetTrunc d (fun _ : ℂ => (0 : ℂ)) = algebraMap ℂ (JetAlgebra d) 0 :=
    (C_6_jet_trunc_ring_hom d (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
  rw [h0, (C_5_jet_coeff_basic d).2.2.2.1 0 d] at h1
  simp only [le_rfl, ↓reduceIte, ite_self] at h1
  exact h1.symm

private theorem sp_taylorCoeff_of_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t ∈ ball (0 : ℂ) r, HasSum (fun n : ℕ => b n * t ^ n) (f t)) :
    ∀ k : ℕ, ampTaylorCoeff f k = b k := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hdiff₀ : DifferentiableOn ℂ f (ball (0 : ℂ) r₀) := fun z hz =>
    (hball₀ hz).differentiableAt.differentiableWithinAt
  let ρ : ℝ := min r r₀ / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hr₀)
  let c : ℕ → ℂ := fun n => b n - ampTaylorCoeff f n
  have hc_sum : ∀ t ∈ ball (0 : ℂ) (min r r₀), HasSum (fun n : ℕ => c n * t ^ n) 0 := by
    intro t ht
    have hT := Complex.hasSum_taylorSeries_on_ball hdiff₀ (ball_subset_ball (min_le_right _ _) ht)
    have hT' : HasSum (fun n : ℕ => ampTaylorCoeff f n * t ^ n) (f t) :=
      hT.congr_fun fun n => by simp only [ampTaylorCoeff, sub_zero, smul_eq_mul]; ring
    have hsub := (hsum t (ball_subset_ball (min_le_left _ _) ht)).sub hT'
    rw [sub_self] at hsub
    exact hsub.congr_fun fun n => by dsimp only [c]; ring
  have hρ_in : (ρ : ℂ) ∈ ball (0 : ℂ) (min r r₀) := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ.le]
    exact half_lt_self (lt_min hr hr₀)
  have hbd_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖c n‖ * ρ ^ n ≤ M := by
    have htend : Tendsto (fun n : ℕ => ‖c n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using ((hc_sum (ρ : ℂ) hρ_in).summable.tendsto_atTop_zero).norm
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
    let M : ℝ := max 1 (∑ n ∈ Finset.range N₀, ‖c n‖ * ρ ^ n)
    refine ⟨M, le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n < N₀
    · exact (Finset.single_le_sum (f := fun m => ‖c m‖ * ρ ^ m)
        (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)) (Finset.mem_range.2 hn)).trans
        (le_max_right _ _)
    · have h1 := hN₀ n (Nat.not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_of_nonneg hρ.le] at h1
      exact h1.le.trans (le_max_left _ _)
  obtain ⟨M, hM0, hMbd⟩ := hbd_ex
  have hc_zero : ∀ k : ℕ, c k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hle_t : ∀ s : ℝ, 0 < s → s < ρ / 2 →
          ‖c k‖ ≤ s * (2 * M / ρ ^ (k + 1)) := by
        intro s hs0 hs_lt
        have hs_in : (s : ℂ) ∈ ball (0 : ℂ) (min r r₀) := by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg hs0.le]
          exact hs_lt.trans ((half_lt_self hρ).trans (half_lt_self (lt_min hr hr₀)))
        have htail : HasSum (fun m : ℕ => c (m + k) * (s : ℂ) ^ (m + k)) 0 := by
          have h := hc_sum (s : ℂ) hs_in
          rw [← hasSum_nat_add_iff' k] at h
          have hfin : ∑ i ∈ Finset.range k, c i * (s : ℂ) ^ i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
          rwa [hfin, sub_zero] at h
        have hsC0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
        have hdiv : HasSum (fun m : ℕ => c (m + k) * (s : ℂ) ^ m) 0 := by
          have h := htail.div_const ((s : ℂ) ^ k)
          rw [zero_div] at h
          exact h.congr_fun fun m => by
            rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero k hsC0)]
        rw [← hasSum_nat_add_iff' 1] at hdiv
        simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at hdiv
        have hmaj_sum : Summable (fun m : ℕ => (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        have hterm_le : ∀ m : ℕ, ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ ≤
            (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m := fun m => by
          rw [norm_mul, norm_pow, Complex.norm_of_nonneg hs0.le]
          have hcn : ‖c (m + 1 + k)‖ ≤ M / ρ ^ (m + 1 + k) :=
            (le_div_iff₀ (pow_pos hρ _)).mpr (hMbd (m + 1 + k))
          have hsr : s / ρ ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
          calc ‖c (m + 1 + k)‖ * s ^ (m + 1)
              ≤ (M / ρ ^ (m + 1 + k)) * s ^ (m + 1) := mul_le_mul_of_nonneg_right hcn (by positivity)
            _ = (s * M / ρ ^ (k + 1)) * (s / ρ) ^ m := by
                have halg : ∀ a b : ℝ, b ≠ 0 →
                    (M / b ^ (m + 1 + k)) * a ^ (m + 1) = (a * M / b ^ (k + 1)) * (a / b) ^ m :=
                  fun a b hb => by
                    rw [div_pow, show m + 1 + k = m + (k + 1) by omega, pow_add, pow_succ a]
                    field_simp [hb]
                exact halg s ρ hρ.ne'
            _ ≤ (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsr m) (by positivity)
        have hnorm_sum : Summable (fun m : ℕ => ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
        have htsum_le : ‖∑' m : ℕ, c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ ≤
            ∑' m : ℕ, (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m :=
          (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_le hmaj_sum)
        rw [hdiv.tsum_eq, norm_neg] at htsum_le
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at htsum_le
        linarith [show (s * M / ρ ^ (k + 1)) * (1 - (1 / 2 : ℝ))⁻¹ = s * (2 * M / ρ ^ (k + 1)) by ring]
      by_contra hne
      have hpos : 0 < ‖c k‖ := norm_pos_iff.mpr hne
      let K : ℝ := 2 * M / ρ ^ (k + 1) + 1
      have hK : 0 < K := by positivity
      let s : ℝ := min (ρ / 4) (‖c k‖ / (2 * K))
      have hs0 : 0 < s := lt_min (by positivity) (by positivity)
      have hs_lt : s < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
      have h1 := hle_t s hs0 hs_lt
      have h2 : s * (2 * M / ρ ^ (k + 1)) < s * K := mul_lt_mul_of_pos_left (by dsimp only [K]; linarith) hs0
      have h3 : s * K ≤ (‖c k‖ / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      have h4 : (‖c k‖ / (2 * K)) * K = ‖c k‖ / 2 := by field_simp [hK.ne']
      linarith
  intro k
  exact (sub_eq_zero.mp (hc_zero k)).symm

private theorem sp_sq_le_four_pow (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk : ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith
    calc ((k + 1 + 1 : ℕ) : ℝ) ^ 2
        ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := hk
      _ ≤ 4 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (4 : ℝ) ^ (k + 1) := by rw [pow_succ']

private theorem sp_cechNormalSeries_fderiv [FT13SeedPrimCtx] {c : ℕ → ℕ → ℕ → ℂ} (hc : CechExpBounded c) :
    ∃ δ : ℝ, 0 < δ ∧
      let U : Set P9Base := {z | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ (2 : ℝ)⁻¹ < ‖z 2‖ ∧ ‖z 2‖ < 2}
      IsOpen U ∧
      ∀ k : Fin 2,
        DifferentiableOn ℂ (fun y => p9BaseD k.castSucc
          (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) y) U ∧
        ∀ z ∈ U, HasSum (fun n : ℕ => p9BaseD k.castSucc
          (fun u : P9Base => cechNormalTerm 2 c n (![u 0, u 1], u 2)) z)
          (p9BaseD k.castSucc
            (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) z) := by
  obtain ⟨A, B, hA, hB, hbd⟩ := hc
  let δ : ℝ := (32 * (B + 1))⁻¹
  have hδ : 0 < δ := by positivity
  let U : Set P9Base := {z | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ (2 : ℝ)⁻¹ < ‖z 2‖ ∧ ‖z 2‖ < 2}
  have hU : IsOpen U :=
    (isOpen_lt ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : P9Base →L[ℂ] ℂ).continuous.norm)
      continuous_const).inter
    ((isOpen_lt ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3) : P9Base →L[ℂ] ℂ).continuous.norm)
      continuous_const).inter
    ((isOpen_lt continuous_const
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ).continuous.norm)).inter
     (isOpen_lt ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ).continuous.norm)
      continuous_const)))
  let fn : ℕ → P9Base → ℂ := fun n u => cechNormalTerm 2 c n (![u 0, u 1], u 2)
  have hfn_diff : ∀ n, DifferentiableOn ℂ (fn n) U := fun n u hu => by
    have hu2 : u 2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹).trans hu.2.2.1)
    have hproj (idx : Fin 3) : DifferentiableAt ℂ (fun y : P9Base => y idx) u :=
      (ContinuousLinearMap.proj (R := ℂ) idx : P9Base →L[ℂ] ℂ).differentiableAt
    have hd : DifferentiableAt ℂ (fn n) u := by
      unfold fn cechNormalTerm cechNormalMonomial cechFiberMonomial
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_const _).mul
          ((((hproj 0).pow _).mul ((hproj 1).pow _)).mul ((hproj 2).zpow (Or.inl hu2)))
    exact hd.differentiableWithinAt
  have hfn_bound : ∀ n, ∀ y ∈ U, ‖fn n y‖ ≤ A * (1 / 4 : ℝ) ^ n := by
    intro n y hy
    unfold fn cechNormalTerm
    by_cases hn4 : n < 4
    · have hjc : cechJCount 2 n = 0 := by unfold cechJCount; omega
      simp only [hjc, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
      positivity
    · have hy2_pos : 0 < ‖y 2‖ := (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹).trans hy.2.2.1
      have hinv2 : ‖y 2‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hy2_pos (by norm_num : (0 : ℝ) < 2)]
        exact hy.2.2.1.le
      have hterm : ∀ a ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (cechJCount 2 n),
          ‖c n a j * cechNormalMonomial n a j (![y 0, y 1], y 2)‖ ≤ A * (2 * B * δ) ^ n := by
        intro a ha j hj
        have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hj_lt : j < n - 3 := by unfold cechJCount at hj; rw [Finset.mem_range] at hj; omega
        unfold cechNormalMonomial cechFiberMonomial
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_pow, norm_zpow]
        have hfib : ‖y 0‖ ^ (n - a) * ‖y 1‖ ^ a ≤ δ ^ n := by
          calc ‖y 0‖ ^ (n - a) * ‖y 1‖ ^ a
              ≤ δ ^ (n - a) * δ ^ a := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy.1.le _)
                (pow_le_pow_left₀ (norm_nonneg _) hy.2.1.le _) (by positivity) (by positivity)
            _ = δ ^ n := by rw [← pow_add, Nat.sub_add_cancel ha_le]
        have hzeta : ‖y 2‖ ^ (-(j : ℤ) - 1) ≤ (2 : ℝ) ^ n := by
          have heq : ‖y 2‖ ^ (-(j : ℤ) - 1) = (‖y 2‖⁻¹) ^ (j + 1) := by
            rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
          rw [heq]
          exact (pow_le_pow_left₀ (by positivity) hinv2 (j + 1)).trans
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j + 1 ≤ n))
        calc ‖c n a j‖ * (‖y 0‖ ^ (n - a) * ‖y 1‖ ^ a * ‖y 2‖ ^ (-(j : ℤ) - 1))
            ≤ (A * B ^ n) * (δ ^ n * (2 : ℝ) ^ n) :=
              mul_le_mul (hbd n a j) (mul_le_mul hfib hzeta (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = A * (2 * B * δ) ^ n := by rw [mul_pow, mul_pow]; ring
      have hsum_le : ‖∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
            c n a j * cechNormalMonomial n a j (![y 0, y 1], y 2)‖ ≤
          ((n + 1 : ℕ) : ℝ) * ((cechJCount 2 n : ℕ) : ℝ) * (A * (2 * B * δ) ^ n) := by
        calc ‖∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
              c n a j * cechNormalMonomial n a j (![y 0, y 1], y 2)‖
            ≤ ∑ a ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.range (cechJCount 2 n),
                c n a j * cechNormalMonomial n a j (![y 0, y 1], y 2)‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
                ‖c n a j * cechNormalMonomial n a j (![y 0, y 1], y 2)‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.range (n + 1), ∑ _j ∈ Finset.range (cechJCount 2 n),
                (A * (2 * B * δ) ^ n) :=
              Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun j hj => hterm a ha j hj
          _ = ((n + 1 : ℕ) : ℝ) * ((cechJCount 2 n : ℕ) : ℝ) * (A * (2 * B * δ) ^ n) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hjc_le : ((cechJCount 2 n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show cechJCount 2 n ≤ n + 1 by unfold cechJCount; omega)
      have hcard_le : ((n + 1 : ℕ) : ℝ) * ((cechJCount 2 n : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
        calc ((n + 1 : ℕ) : ℝ) * ((cechJCount 2 n : ℕ) : ℝ)
            ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hjc_le (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) ^ 2 := (sq _).symm
          _ ≤ (4 : ℝ) ^ n := sp_sq_le_four_pow n
      have hbase_le : 4 * (2 * B * δ) ≤ 1 / 4 := by
        dsimp only [δ]
        have hBp : 0 < B + 1 := by linarith
        rw [show 4 * (2 * B * (32 * (B + 1))⁻¹) = (B / (B + 1)) * (1 / 4) by field_simp [hBp.ne']; ring]
        have hdiv : B / (B + 1) ≤ 1 := (div_le_one hBp).mpr (by linarith)
        linarith
      calc ‖∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
              c n a j * cechNormalMonomial n a j (![y 0, y 1], y 2)‖
          ≤ ((n + 1 : ℕ) : ℝ) * ((cechJCount 2 n : ℕ) : ℝ) * (A * (2 * B * δ) ^ n) := hsum_le
        _ ≤ (4 : ℝ) ^ n * (A * (2 * B * δ) ^ n) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = A * (4 * (2 * B * δ)) ^ n := by rw [mul_pow (4 : ℝ) (2 * B * δ) n]; ring
        _ ≤ A * (1 / 4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le n) hA
  have hloc : ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ y ∈ Metric.ball x ε, ‖fn n y‖ ≤ u n := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    exact ⟨ε, hε, hsub, fun n => A * (1 / 4 : ℝ) ^ n,
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A,
      fun n y hy => hfn_bound n y (hsub hy)⟩
  have hfd := C_holo_series_fderiv P9Base ℕ U fn hU hfn_diff hloc
  refine ⟨δ, hδ, hU, fun k => ?_⟩
  let g : ℕ → P9Base → ℂ := fun n y => fderiv ℂ (fn n) y (Pi.single k.castSucc 1)
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) U := fun n y hy => by
    have hfa : AnalyticAt ℂ (fn n) y := by
      have hu2 : y 2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹).trans hy.2.2.1)
      have hproj (idx : Fin 3) : AnalyticAt ℂ (fun u : P9Base => u idx) y :=
        (ContinuousLinearMap.proj (R := ℂ) idx : P9Base →L[ℂ] ℂ).analyticAt y
      unfold fn cechNormalTerm cechNormalMonomial cechFiberMonomial
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun j _ =>
        analyticAt_const.fun_mul ((((hproj 0).pow _).fun_mul ((hproj 1).pow _)).fun_mul ?_)
      have hzpow : AnalyticAt ℂ (fun u : P9Base => (u 2)⁻¹ ^ (j + 1)) y :=
        ((hproj 2).fun_inv hu2).pow (j + 1)
      refine hzpow.congr ?_
      filter_upwards [(hproj 2).continuousAt.eventually_ne hu2] with u hu
      rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
    have hga : AnalyticAt ℂ (g n) y :=
      AnalyticAt.comp
        (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single k.castSucc (1 : ℂ) : P9Base))
        (f := fderiv ℂ (fn n))
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k.castSucc (1 : ℂ) : P9Base)).analyticAt _)
        hfa.fderiv
    exact hga.differentiableAt.differentiableWithinAt
  have hgd := C_holo_series_differentiable P9Base ℕ U g hU hg_diff (hfd.2 (Pi.single k.castSucc 1))
  have htsum_eq : ∀ y ∈ U, p9BaseD k.castSucc (fun u => cechNormalSeries 2 c (![u 0, u 1], u 2)) y =
      ∑' n : ℕ, g n y := fun y hy => hfd.1 y hy (Pi.single k.castSucc 1)
  exact ⟨hgd.1.congr htsum_eq, fun z hz => (htsum_eq z hz).symm ▸ hgd.2 z hz⟩

private theorem sp_cechNormalTerm_baseD_eq (c : ℕ → ℕ → ℕ → ℂ) (n : ℕ) {y : P9Base} (hy2 : y 2 ≠ 0) :
    p9BaseD 0 (fun u : P9Base => cechNormalTerm 2 c n (![u 0, u 1], u 2)) y =
      ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
        c n a j * p9BaseD 0 (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y ∧
    p9BaseD 1 (fun u : P9Base => cechNormalTerm 2 c n (![u 0, u 1], u 2)) y =
      ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
        c n a j * p9BaseD 1 (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y ∧
    ∀ a j : ℕ,
      p9BaseD 0 (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y =
        ((n - a : ℕ) : ℂ) * y 0 ^ (n - a - 1) * y 1 ^ a * y 2 ^ (-(j : ℤ) - 1) ∧
      p9BaseD 1 (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y =
        (a : ℂ) * y 0 ^ (n - a) * y 1 ^ (a - 1) * y 2 ^ (-(j : ℤ) - 1) := by
  have hmon : ∀ a j : ℕ,
      DifferentiableAt ℂ (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y ∧
      p9BaseD 0 (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y =
        ((n - a : ℕ) : ℂ) * y 0 ^ (n - a - 1) * y 1 ^ a * y 2 ^ (-(j : ℤ) - 1) ∧
      p9BaseD 1 (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y =
        (a : ℂ) * y 0 ^ (n - a) * y 1 ^ (a - 1) * y 2 ^ (-(j : ℤ) - 1) := by
    intro a j
    have hFeq : (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) =
        fun u : P9Base => u 0 ^ (n - a) * u 1 ^ a * u 2 ^ (-(j : ℤ) - 1) := by
      funext u; simp [cechNormalMonomial, cechFiberMonomial]
    have hbase (idx : Fin 3) : HasFDerivAt (fun u : P9Base => u idx)
        (ContinuousLinearMap.proj (R := ℂ) idx) y :=
      (ContinuousLinearMap.proj (R := ℂ) idx : P9Base →L[ℂ] ℂ).hasFDerivAt
    have h0 : HasFDerivAt (fun u : P9Base => u 0 ^ (n - a))
        ((((n - a : ℕ) : ℂ) * y 0 ^ (n - a - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : P9Base →L[ℂ] ℂ)) y := by
      simpa [smul_smul] using (hbase 0).pow (n - a)
    have h1 : HasFDerivAt (fun u : P9Base => u 1 ^ a)
        (((a : ℂ) * y 1 ^ (a - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3) : P9Base →L[ℂ] ℂ)) y := by
      simpa [smul_smul] using (hbase 1).pow a
    have h2 : HasFDerivAt (fun u : P9Base => u 2 ^ (-(j : ℤ) - 1))
        ((((-(j : ℤ) - 1 : ℤ) : ℂ) * y 2 ^ (-(j : ℤ) - 1 - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ)) y := by
      have hz := (hasDerivAt_zpow (-(j : ℤ) - 1) (y 2) (Or.inl hy2)).hasFDerivAt
      have hc := hz.comp y (hbase 2)
      have heq : (ContinuousLinearMap.toSpanSingleton ℂ
          (((-(j : ℤ) - 1 : ℤ) : ℂ) * y 2 ^ (-(j : ℤ) - 1 - 1))).comp
          (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ) =
          ((((-(j : ℤ) - 1 : ℤ) : ℂ) * y 2 ^ (-(j : ℤ) - 1 - 1)) •
            (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3) : P9Base →L[ℂ] ℂ)) := by
        ext v; simp [mul_comm]
      rw [heq] at hc
      exact hc
    have htot := (h0.fun_mul h1).fun_mul h2
    rw [hFeq]
    refine ⟨htot.differentiableAt, ?_, ?_⟩
    · unfold p9BaseD; rw [htot.fderiv]
      simp; ring
    · unfold p9BaseD; rw [htot.fderiv]
      simp; ring
  have hlin (idx : Fin 3) :
      p9BaseD idx (fun u : P9Base => cechNormalTerm 2 c n (![u 0, u 1], u 2)) y =
        ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
          c n a j * p9BaseD idx (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y := by
    have hsum_d : HasFDerivAt (fun u : P9Base => cechNormalTerm 2 c n (![u 0, u 1], u 2))
        (∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount 2 n),
          c n a j • fderiv ℂ (fun u : P9Base => cechNormalMonomial n a j (![u 0, u 1], u 2)) y) y := by
      unfold cechNormalTerm
      exact HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun j _ =>
        (hmon a j).1.hasFDerivAt.const_mul (c n a j)
    unfold p9BaseD
    rw [hsum_d.fderiv]
    simp [smul_eq_mul]
  exact ⟨hlin 0, hlin 1, fun a j => (hmon a j).2⟩

private theorem sp_cechNormalTerm_baseD_scale (c : ℕ → ℕ → ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n)
    {u : P9Base} (hu2 : u 2 ≠ 0) (t : ℂ) (k : Fin 2) :
    p9BaseD k.castSucc (fun y : P9Base => cechNormalTerm 2 c n (![y 0, y 1], y 2))
        ![t * u 0, t * u 1, u 2] =
      t ^ (n - 1) * p9BaseD k.castSucc (fun y : P9Base => cechNormalTerm 2 c n (![y 0, y 1], y 2)) u := by
  have htu2 : (![t * u 0, t * u 1, u 2] : P9Base) 2 ≠ 0 := by simpa using hu2
  obtain ⟨h0t, h1t, hmt⟩ := sp_cechNormalTerm_baseD_eq c n htu2
  obtain ⟨h0u, h1u, hmu⟩ := sp_cechNormalTerm_baseD_eq c n hu2
  fin_cases k
  · change p9BaseD 0 _ _ = t ^ (n - 1) * p9BaseD 0 _ _
    rw [h0t, h0u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hmt a j).1, (hmu a j).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    by_cases han : a = n
    · subst han; simp
    · rw [mul_pow, mul_pow]
      have hexp : n - a - 1 + a = n - 1 := by omega
      calc c n a j * (((n - a : ℕ) : ℂ) * (t ^ (n - a - 1) * u 0 ^ (n - a - 1)) *
              (t ^ a * u 1 ^ a) * u 2 ^ (-(j : ℤ) - 1))
          = (t ^ (n - a - 1) * t ^ a) * (c n a j * (((n - a : ℕ) : ℂ) * u 0 ^ (n - a - 1) *
              u 1 ^ a * u 2 ^ (-(j : ℤ) - 1))) := by ring
        _ = t ^ (n - 1) * (c n a j * (((n - a : ℕ) : ℂ) * u 0 ^ (n - a - 1) *
              u 1 ^ a * u 2 ^ (-(j : ℤ) - 1))) := by rw [← pow_add, hexp]
  · change p9BaseD 1 _ _ = t ^ (n - 1) * p9BaseD 1 _ _
    rw [h1t, h1u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hmt a j).2, (hmu a j).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    cases a with
    | zero => simp
    | succ a' =>
      rw [mul_pow, mul_pow]
      have hexp : n - (a' + 1) + (a' + 1 - 1) = n - 1 := by omega
      calc c n (a' + 1) j * (((a' + 1 : ℕ) : ℂ) * (t ^ (n - (a' + 1)) * u 0 ^ (n - (a' + 1))) *
              (t ^ (a' + 1 - 1) * u 1 ^ (a' + 1 - 1)) * u 2 ^ (-(j : ℤ) - 1))
          = (t ^ (n - (a' + 1)) * t ^ (a' + 1 - 1)) * (c n (a' + 1) j * (((a' + 1 : ℕ) : ℂ) *
              u 0 ^ (n - (a' + 1)) * u 1 ^ (a' + 1 - 1) * u 2 ^ (-(j : ℤ) - 1))) := by ring
        _ = t ^ (n - 1) * (c n (a' + 1) j * (((a' + 1 : ℕ) : ℂ) *
              u 0 ^ (n - (a' + 1)) * u 1 ^ (a' + 1 - 1) * u 2 ^ (-(j : ℤ) - 1))) := by
            rw [← pow_add, hexp]

private theorem sp_cechNormalSeries_posLift_taylor [FT13SeedPrimCtx] {c : ℕ → ℕ → ℕ → ℂ} (hc : CechExpBounded c)
    (m : ℕ) (x : MPt) {ϱ ζ : ℂ} (hζ1 : (2 : ℝ)⁻¹ < ‖ζ‖) (hζ2 : ‖ζ‖ < 2) :
    let w_t : ℂ → P9Pt := fun t =>
      ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
        -(t * (x (0, 1) + ϱ * x (1, 1))), ζ]
    ampTaylorCoeff (fun t : ℂ =>
      p9PosLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) (m + 3) =
      p9PosLift (fun u : P9Base => cechNormalTerm 2 c (m + 4) (![u 0, u 1], u 2)) (w_t 1) := by
  intro w_t
  obtain ⟨δ, hδ, hU, hfd⟩ := sp_cechNormalSeries_fderiv hc
  let a0 : ℂ := x (0, 0) + ζ * x (0, 1)
  let b0 : ℂ := x (1, 0) + ζ * x (1, 1)
  let r_t : ℝ := δ / (‖a0‖ + ‖b0‖ + 1)
  have hr_t : 0 < r_t := div_pos hδ (by positivity)
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹).trans hζ1)
  let γ : ℂ → P9Base := fun t => p9PosChart (w_t t)
  have hγ_mem : ∀ t ∈ ball (0 : ℂ) r_t,
      γ t ∈ {z : P9Base | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ (2 : ℝ)⁻¹ < ‖z 2‖ ∧ ‖z 2‖ < 2} := by
    intro t ht
    have htn : ‖t‖ < δ / (‖a0‖ + ‖b0‖ + 1) := mem_ball_zero_iff.mp ht
    have hden : 0 < ‖a0‖ + ‖b0‖ + 1 := by positivity
    refine ⟨?_, ?_, hζ1, hζ2⟩
    · change ‖t * a0‖ < δ; rw [norm_mul]
      calc ‖t‖ * ‖a0‖ ≤ (δ / (‖a0‖ + ‖b0‖ + 1)) * ‖a0‖ := mul_le_mul_of_nonneg_right htn.le (norm_nonneg _)
        _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg b0]
    · change ‖t * b0‖ < δ; rw [norm_mul]
      calc ‖t‖ * ‖b0‖ ≤ (δ / (‖a0‖ + ‖b0‖ + 1)) * ‖b0‖ := mul_le_mul_of_nonneg_right htn.le (norm_nonneg _)
        _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg a0]
  have hγ_diff : DifferentiableOn ℂ γ (ball (0 : ℂ) r_t) := fun t _ =>
    (differentiableAt_pi.2 fun idx => by
      fin_cases idx
      · exact differentiableAt_id.mul (differentiableAt_const _)
      · exact differentiableAt_id.mul (differentiableAt_const _)
      · exact differentiableAt_const _).differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ (fun t =>
      p9PosLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) (ball (0 : ℂ) r_t) :=
    ((hfd 1).1.comp hγ_diff hγ_mem).sub ((differentiableOn_const ϱ).mul ((hfd 0).1.comp hγ_diff hγ_mem))
  have hf_ana : AnalyticAt ℂ (fun t =>
      p9PosLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) 0 :=
    hf_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr_t))
  have hsum : ∀ t ∈ ball (0 : ℂ) r_t,
      HasSum (fun k : ℕ =>
        p9PosLift (fun u : P9Base => cechNormalTerm 2 c (k + 1) (![u 0, u 1], u 2)) (w_t 1) * t ^ k)
        (p9PosLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) := by
    intro t ht
    have hs1 := (hfd 1).2 (γ t) (hγ_mem t ht)
    have hs0 := ((hfd 0).2 (γ t) (hγ_mem t ht)).mul_left ϱ
    have hcomb := hs1.sub hs0
    rw [← hasSum_nat_add_iff' 1] at hcomb
    have h0 : p9PosLift (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (w_t t) = 0 := by
      have hz : (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) = fun _ => 0 := by
        funext u; simp [cechNormalTerm, cechJCount]
      unfold p9PosLift p9BaseD; rw [hz]; simp
    simp only [Finset.sum_range_one] at hcomb
    have hsub0 : (p9BaseD (Fin.castSucc (1 : Fin 2)) (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (γ t) -
          ϱ * p9BaseD (Fin.castSucc (0 : Fin 2)) (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (γ t)) -
        (p9BaseD (Fin.castSucc (1 : Fin 2)) (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (γ t) -
          ϱ * p9BaseD (Fin.castSucc (0 : Fin 2)) (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (γ t)) =
        p9PosLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t) := by
      change p9PosLift _ (w_t t) - p9PosLift (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (w_t t) = _
      rw [h0, sub_zero]
    rw [hsub0] at hcomb
    refine hcomb.congr_fun fun k => ?_
    have hγeq : γ t = ![t * (p9PosChart (w_t 1) 0), t * (p9PosChart (w_t 1) 1), p9PosChart (w_t 1) 2] := by
      funext idx; fin_cases idx <;> simp [γ, p9PosChart, w_t]
    have hsc0 := sp_cechNormalTerm_baseD_scale c (n := k + 1) (u := p9PosChart (w_t 1)) (Nat.succ_pos k) (by simpa [p9PosChart, w_t] using hζ0) t 0
    have hsc1 := sp_cechNormalTerm_baseD_scale c (n := k + 1) (u := p9PosChart (w_t 1)) (Nat.succ_pos k) (by simpa [p9PosChart, w_t] using hζ0) t 1
    rw [← hγeq] at hsc0 hsc1
    simp only [Nat.add_sub_cancel] at hsc0 hsc1
    change (p9BaseD (Fin.castSucc (1 : Fin 2)) _ (p9PosChart (w_t 1)) -
        ϱ * p9BaseD (Fin.castSucc (0 : Fin 2)) _ (p9PosChart (w_t 1))) * t ^ k =
      p9BaseD (Fin.castSucc (1 : Fin 2)) _ (γ t) - ϱ * p9BaseD (Fin.castSucc (0 : Fin 2)) _ (γ t)
    rw [hsc0, hsc1]; ring
  exact sp_taylorCoeff_of_series hf_ana hr_t hsum (m + 3)

private theorem sp_cechNormalSeries_negLift_taylor [FT13SeedPrimCtx] {c : ℕ → ℕ → ℕ → ℂ} (hc : CechExpBounded c)
    (m : ℕ) (x : MPt) {ϱ ζ : ℂ} (hϱ1 : (2 : ℝ)⁻¹ < ‖ϱ‖) (hϱ2 : ‖ϱ‖ < 2) :
    let w_t : ℂ → P9Pt := fun t =>
      ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
        -(t * (x (0, 1) + ϱ * x (1, 1))), ζ]
    ampTaylorCoeff (fun t : ℂ =>
      p9NegLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) (m + 3) =
      p9NegLift (fun u : P9Base => cechNormalTerm 2 c (m + 4) (![u 0, u 1], u 2)) (w_t 1) := by
  intro w_t
  obtain ⟨δ, hδ, hU, hfd⟩ := sp_cechNormalSeries_fderiv hc
  let e0 : ℂ := p9NegChart (w_t 1) 0
  let s0 : ℂ := p9NegChart (w_t 1) 1
  let r_t : ℝ := δ / (‖e0‖ + ‖s0‖ + 1)
  have hr_t : 0 < r_t := div_pos hδ (by positivity)
  have hϱ0 : ϱ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹).trans hϱ1)
  let γ : ℂ → P9Base := fun t => p9NegChart (w_t t)
  have hγ_eq : ∀ t : ℂ, γ t = ![t * e0, t * s0, ϱ] := fun t => by
    funext idx; fin_cases idx <;> simp [γ, p9NegChart, w_t, e0, s0] <;> ring
  have hγ_mem : ∀ t ∈ ball (0 : ℂ) r_t,
      γ t ∈ {z : P9Base | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ (2 : ℝ)⁻¹ < ‖z 2‖ ∧ ‖z 2‖ < 2} := by
    intro t ht
    rw [hγ_eq t]
    have htn : ‖t‖ < δ / (‖e0‖ + ‖s0‖ + 1) := mem_ball_zero_iff.mp ht
    have hden : 0 < ‖e0‖ + ‖s0‖ + 1 := by positivity
    refine ⟨?_, ?_, hϱ1, hϱ2⟩
    · change ‖t * e0‖ < δ; rw [norm_mul]
      calc ‖t‖ * ‖e0‖ ≤ (δ / (‖e0‖ + ‖s0‖ + 1)) * ‖e0‖ := mul_le_mul_of_nonneg_right htn.le (norm_nonneg _)
        _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg s0]
    · change ‖t * s0‖ < δ; rw [norm_mul]
      calc ‖t‖ * ‖s0‖ ≤ (δ / (‖e0‖ + ‖s0‖ + 1)) * ‖s0‖ := mul_le_mul_of_nonneg_right htn.le (norm_nonneg _)
        _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg e0]
  have hγ_diff : DifferentiableOn ℂ γ (ball (0 : ℂ) r_t) := fun t _ => by
    have heq : γ = fun t => ![t * e0, t * s0, ϱ] := funext hγ_eq
    rw [heq]
    exact (differentiableAt_pi.2 fun idx => by
      fin_cases idx
      · exact differentiableAt_id.mul (differentiableAt_const _)
      · exact differentiableAt_id.mul (differentiableAt_const _)
      · exact differentiableAt_const _).differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ (fun t =>
      p9NegLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) (ball (0 : ℂ) r_t) :=
    (((hfd 1).1.comp hγ_diff hγ_mem).neg).add ((differentiableOn_const ζ).mul ((hfd 0).1.comp hγ_diff hγ_mem))
  have hf_ana : AnalyticAt ℂ (fun t =>
      p9NegLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) 0 :=
    hf_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr_t))
  have hsum : ∀ t ∈ ball (0 : ℂ) r_t,
      HasSum (fun k : ℕ =>
        p9NegLift (fun u : P9Base => cechNormalTerm 2 c (k + 1) (![u 0, u 1], u 2)) (w_t 1) * t ^ k)
        (p9NegLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t)) := by
    intro t ht
    have hs1 := ((hfd 1).2 (γ t) (hγ_mem t ht)).neg
    have hs0 := ((hfd 0).2 (γ t) (hγ_mem t ht)).mul_left ζ
    have hcomb := hs1.add hs0
    rw [← hasSum_nat_add_iff' 1] at hcomb
    have h0 : p9NegLift (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (w_t t) = 0 := by
      have hz : (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) = fun _ => 0 := by
        funext u; simp [cechNormalTerm, cechJCount]
      unfold p9NegLift p9BaseD; rw [hz]; simp
    simp only [Finset.sum_range_one] at hcomb
    have hsub0 : (-p9BaseD (Fin.castSucc (1 : Fin 2)) (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (γ t) +
          ζ * p9BaseD (Fin.castSucc (0 : Fin 2)) (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (γ t)) -
        (-p9BaseD (Fin.castSucc (1 : Fin 2)) (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (γ t) +
          ζ * p9BaseD (Fin.castSucc (0 : Fin 2)) (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (γ t)) =
        p9NegLift (fun u : P9Base => cechNormalSeries 2 c (![u 0, u 1], u 2)) (w_t t) := by
      change p9NegLift _ (w_t t) - p9NegLift (fun u : P9Base => cechNormalTerm 2 c 0 (![u 0, u 1], u 2)) (w_t t) = _
      rw [h0, sub_zero]
    rw [hsub0] at hcomb
    refine hcomb.congr_fun fun k => ?_
    have hγ1 : γ t = ![t * (p9NegChart (w_t 1) 0), t * (p9NegChart (w_t 1) 1), p9NegChart (w_t 1) 2] :=
      hγ_eq t
    have hsc0 := sp_cechNormalTerm_baseD_scale c (n := k + 1) (u := p9NegChart (w_t 1)) (Nat.succ_pos k) (by simpa [p9NegChart, w_t] using hϱ0) t 0
    have hsc1 := sp_cechNormalTerm_baseD_scale c (n := k + 1) (u := p9NegChart (w_t 1)) (Nat.succ_pos k) (by simpa [p9NegChart, w_t] using hϱ0) t 1
    rw [← hγ1] at hsc0 hsc1
    simp only [Nat.add_sub_cancel] at hsc0 hsc1
    change (-p9BaseD (Fin.castSucc (1 : Fin 2)) _ (p9NegChart (w_t 1)) +
        ζ * p9BaseD (Fin.castSucc (0 : Fin 2)) _ (p9NegChart (w_t 1))) * t ^ k =
      -p9BaseD (Fin.castSucc (1 : Fin 2)) _ (γ t) + ζ * p9BaseD (Fin.castSucc (0 : Fin 2)) _ (γ t)
    rw [hsc0, hsc1]; ring
  exact sp_taylorCoeff_of_series hf_ana hr_t hsum (m + 3)

/-! ## Part 7: Assembly of `ft13_seed_primitives_of_originalInput` (M4 Core) -/

private theorem sp_originalInput_expBounded [FT13SeedPrimCtx] {a : OriginalInputRep} (ha : IsOriginalInput a) :
    CechExpBounded (residuePlusArray (generationPlus a)) ∧
    CechExpBounded (derivedDualArray (residueMinusArray (generationMinus a))) := by
  constructor
  · obtain ⟨U, hU, δ', ρ', hδ', hρ', hδle, hρle, aN, aS, haN, haS, hsum⟩ :=
      C_3_1_residue_correspondence.1.1 a.1.1 a.1.2.1 a.1.2.2 ha.1
    have hcoh : CechCohomologous 2 a.1.1 a.1.2.1 a.1.2.2 δ' ρ' (residueEncoderPlus U) :=
      ⟨δ', ρ', hδ', hρ', hδle, le_rfl, hρle, le_rfl, aN, aS, haN, haS, fun p hp => by
        have ht : residueEncoderPlus U p = a.1.2.2 p - cechDiff 2 aN aS p := (hsum p hp).tsum_eq
        linear_combination -ht⟩
    obtain ⟨_, _, _, hrec⟩ := C_3_1_residue_contour_rep_independent.1.2 U hU a.1.1 a.1.2.1 a.1.2.2
      δ' ρ' ha.1 hcoh
    have hUeq : generationPlus a = U := funext hrec
    rw [hUeq]
    exact (C_3_1_residue_factorial_iff_exp.1 U).mp hU
  · obtain ⟨U, hU, δ', ρ', hδ', hρ', hδle, hρle, aN, aS, haN, haS, hsum⟩ :=
      C_3_1_residue_correspondence.2.1 a.2.1 a.2.2.1 a.2.2.2 ha.2
    have hcoh : CechCohomologous (-6) a.2.1 a.2.2.1 a.2.2.2 δ' ρ' (residueEncoderMinus U) :=
      ⟨δ', ρ', hδ', hρ', hδle, le_rfl, hρle, le_rfl, aN, aS, haN, haS, fun p hp => by
        have ht : residueEncoderMinus U p = a.2.2.2 p - cechDiff (-6) aN aS p := (hsum p hp).tsum_eq
        linear_combination -ht⟩
    obtain ⟨_, _, _, hrec⟩ := C_3_1_residue_contour_rep_independent.2.2 U hU a.2.1 a.2.2.1 a.2.2.2
      δ' ρ' ha.2 hcoh
    have hUeq : generationMinus a = U := funext hrec
    rw [hUeq]
    obtain ⟨A, B, hA, hB, hbd⟩ := (C_3_1_residue_factorial_iff_exp.2 U).mp hU
    exact ⟨A, 2 * max B 1, hA, by positivity,
      C_5_derived_dual_exp_transfer.1 _ A B hB (C_3_1_residue_encoder_supported.2 U) hbd⟩

private theorem sp_d5LinRicci_add (H₁ H₂ : D5Tensor) :
    d5LinRicci (H₁ + H₂) = d5LinRicci H₁ + d5LinRicci H₂ := by
  funext b c
  change (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d •
    (1 / 2 : ℂ) • (d5PD a (d5PD c (H₁ b d + H₂ b d)) + d5PD b (d5PD d (H₁ a c + H₂ a c)) -
      d5PD a (d5PD d (H₁ b c + H₂ b c)) - d5PD b (d5PD c (H₁ a d + H₂ a d)))) =
    (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d •
      (1 / 2 : ℂ) • (d5PD a (d5PD c (H₁ b d)) + d5PD b (d5PD d (H₁ a c)) -
        d5PD a (d5PD d (H₁ b c)) - d5PD b (d5PD c (H₁ a d)))) +
    (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d •
      (1 / 2 : ℂ) • (d5PD a (d5PD c (H₂ b d)) + d5PD b (d5PD d (H₂ a c)) -
        d5PD a (d5PD d (H₂ b c)) - d5PD b (d5PD c (H₂ a d))))
  simp only [map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [smul_add, smul_sub]; abel

private theorem sp_d5LinRicci_smul (c : ℂ) (H : D5Tensor) :
    d5LinRicci (c • H) = c • d5LinRicci H := by
  funext b d
  change (∑ a : Index, ∑ e : Index, FixedTangent.metricInverse a e •
    (1 / 2 : ℂ) • (d5PD a (d5PD d (c • H b e)) + d5PD b (d5PD e (c • H a d)) -
      d5PD a (d5PD e (c • H b d)) - d5PD b (d5PD d (c • H a e)))) =
    c • (∑ a : Index, ∑ e : Index, FixedTangent.metricInverse a e •
      (1 / 2 : ℂ) • (d5PD a (d5PD d (H b e)) + d5PD b (d5PD e (H a d)) -
        d5PD a (d5PD e (H b d)) - d5PD b (d5PD d (H a e))))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [map_smul, ← smul_add, ← smul_sub, smul_smul]; congr 1; ring

private theorem sp_d5LinRicci_sum {ι : Type*} (s : Finset ι) (F : ι → D5Tensor) :
    d5LinRicci (∑ i ∈ s, F i) = ∑ i ∈ s, d5LinRicci (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    funext b c
    change (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d •
      (1 / 2 : ℂ) • (d5PD a (d5PD c 0) + d5PD b (d5PD d 0) - d5PD a (d5PD d 0) - d5PD b (d5PD c 0))) = 0
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, sp_d5LinRicci_add, ih, Finset.sum_insert hi]

private theorem spSwapPoly_coeff (P : D5Poly) (e : Index →₀ ℕ) :
    (spSwapPoly P).coeff e = P.coeff (Finsupp.mapDomain Prod.swap e) := by
  have hinv : Finsupp.mapDomain Prod.swap (Finsupp.mapDomain Prod.swap e) = e := by
    rw [← Finsupp.mapDomain_comp]
    have hs : Prod.swap ∘ Prod.swap = (id : Index → Index) := funext fun ⟨_, _⟩ => rfl
    rw [hs, Finsupp.mapDomain_id]
  conv_lhs => rw [← hinv]
  exact MvPolynomial.coeff_rename_mapDomain Prod.swap Prod.swap_injective P _

private theorem spNegU_hom {m a j : ℕ} (hj : j ≤ m + 4) (q : K5Dir) :
    spNegU00 m a j q ∈ d5Hom (m + 3) ∧ spNegU10 m a j q ∈ d5Hom (m + 3) ∧
      spNegU01 m a j q ∈ d5Hom (m + 3) := by
  have h := spPosU_hom hj a ![q 1, q 0]
  exact ⟨(d5Hom (m + 3)).smul_mem _ (spSwapPoly_hom h.1),
    (d5Hom (m + 3)).smul_mem _ (spSwapPoly_hom h.2.2),
    (d5Hom (m + 3)).smul_mem _ (spSwapPoly_hom h.2.1)⟩

private theorem spNegU_analytic (m a j : ℕ) (e : Index →₀ ℕ) :
    AnalyticOnNhd ℂ (fun q => (spNegU00 m a j q).coeff e) Set.univ ∧
    AnalyticOnNhd ℂ (fun q => (spNegU10 m a j q).coeff e) Set.univ ∧
    AnalyticOnNhd ℂ (fun q => (spNegU01 m a j q).coeff e) Set.univ := by
  let e' : Index →₀ ℕ := Finsupp.mapDomain Prod.swap e
  have hpos := spPosU_analytic m j a e'
  have hsw : ∀ q : K5Dir, AnalyticAt ℂ (fun w : K5Dir => (![w 1, w 0] : K5Dir)) q := fun q =>
    AnalyticAt.pi fun idx => by
      fin_cases idx
      · exact (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : K5Dir →L[ℂ] ℂ).analyticAt q
      · exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : K5Dir →L[ℂ] ℂ).analyticAt q
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_⟩
  · have heq : (fun w : K5Dir => (spNegU00 m a j w).coeff e) =
        fun w => ((-1 : ℂ) ^ m) * (spPosU00 m j a ![w 1, w 0]).coeff e' := funext fun w => by
      simp only [spNegU00, MvPolynomial.coeff_smul, spSwapPoly_coeff, smul_eq_mul, e']
    rw [heq]
    exact analyticAt_const.fun_mul (AnalyticAt.comp (g := fun w => (spPosU00 m j a w).coeff e')
      (f := fun w : K5Dir => ![w 1, w 0]) (hpos.1 _ (Set.mem_univ _)) (hsw q))
  · have heq : (fun w : K5Dir => (spNegU10 m a j w).coeff e) =
        fun w => ((-1 : ℂ) ^ m) * (spPosU01 m j a ![w 1, w 0]).coeff e' := funext fun w => by
      simp only [spNegU10, MvPolynomial.coeff_smul, spSwapPoly_coeff, smul_eq_mul, e']
    rw [heq]
    exact analyticAt_const.fun_mul (AnalyticAt.comp (g := fun w => (spPosU01 m j a w).coeff e')
      (f := fun w : K5Dir => ![w 1, w 0]) (hpos.2.2 _ (Set.mem_univ _)) (hsw q))
  · have heq : (fun w : K5Dir => (spNegU01 m a j w).coeff e) =
        fun w => ((-1 : ℂ) ^ m) * (spPosU10 m j a ![w 1, w 0]).coeff e' := funext fun w => by
      simp only [spNegU01, MvPolynomial.coeff_smul, spSwapPoly_coeff, smul_eq_mul, e']
    rw [heq]
    exact analyticAt_const.fun_mul (AnalyticAt.comp (g := fun w => (spPosU10 m j a w).coeff e')
      (f := fun w : K5Dir => ![w 1, w 0]) (hpos.2.1 _ (Set.mem_univ _)) (hsw q))

private theorem sp_residuePlusComp_fin (m : ℕ) (U : Spinor.FreePlus ℂ m)
    (a₁ : Fin (m + 5)) (j₁ : Fin (m + 1)) :
    residuePlusComp m U a₁.1 j₁.1 = Spinor.mixedComponent ℂ (m + 4) m a₁ j₁ U := by
  unfold residuePlusComp
  split_ifs with h
  · rfl
  · exact absurd ⟨Nat.lt_succ_iff.mp a₁.2, Nat.lt_succ_iff.mp j₁.2⟩ h

private theorem sp_residueMinusComp_fin (m : ℕ) (U : Spinor.FreeMinus ℂ m)
    (a₁ : Fin (m + 1)) (j₁ : Fin (m + 5)) :
    residueMinusComp m U a₁.1 j₁.1 = Spinor.mixedComponent ℂ m (m + 4) a₁ j₁ U := by
  unfold residueMinusComp
  split_ifs with h
  · rfl
  · exact absurd ⟨Nat.lt_succ_iff.mp a₁.2, Nat.lt_succ_iff.mp j₁.2⟩ h

private theorem sp_residuePlusArray_add4 (U : (r : ℕ) → Spinor.FreePlus ℂ r) (m a j : ℕ) :
    residuePlusArray U (m + 4) a j =
      residuePlusComp m (U m) a j / (((m + 4 - a).factorial * a.factorial : ℕ) : ℂ) := by
  unfold residuePlusArray
  split_ifs with h4
  · generalize h : m + 4 - 4 = k
    have hk : k = m := h ▸ Nat.add_sub_cancel m 4
    subst hk
    rfl
  · exact absurd (Nat.le_add_left 4 m) h4

private theorem sp_derivedDualArray_add4 (U : (r : ℕ) → Spinor.FreeMinus ℂ r) (m a j : ℕ) :
    derivedDualArray (residueMinusArray U) (m + 4) j a =
      derivedDualMultiplier m a j *
        (residueMinusComp m (U m) a j / (((m - a).factorial * a.factorial : ℕ) : ℂ)) := by
  unfold derivedDualArray
  split_ifs with h4
  · rw [Nat.add_sub_cancel, residueMinusArray]
  · exact absurd (Nat.le_add_left 4 m) h4

/-- **Explicit seed primitives for original input (M4 Core)**: for every original input `a`
(`IsOriginalInput a`) and every degree `m : ℕ`, there exist a symmetric trace-free homogeneous
metric polynomial `h ∈ d5SymTF (m + 2)` representing `d5Iota (m + 2) (generationPlus a m, generationMinus a m)`
and global polynomial null-ray primitives `u00, u10, u01 : K5Dir → D5Poly` of degree `m + 3` whose
two-edge gluing differences equal the degree-`(m + 3)` radial Taylor coefficients of
`generationInitialPlus a` and `generationInitialMinus a` on the annulus `2⁻¹ < ‖·‖ < 2`. -/
private theorem ft13_seed_primitives_of_originalInput [FT13SeedPrimCtx] {a : OriginalInputRep} (ha : IsOriginalInput a)
    (m : ℕ) :
    ∃ (h : d5SymTF (m + 2)) (u00 u10 u01 : K5Dir → D5Poly),
      (Submodule.Quotient.mk h : D5C (m + 2)) =
        d5Iota (m + 2) (generationPlus a m, generationMinus a m) ∧
      (∀ q : K5Dir, u00 q ∈ d5Hom (m + 3) ∧ u10 q ∈ d5Hom (m + 3) ∧ u01 q ∈ d5Hom (m + 3)) ∧
      (∀ e : Index →₀ ℕ,
        AnalyticOnNhd ℂ (fun q => (u00 q).coeff e) Set.univ ∧
        AnalyticOnNhd ℂ (fun q => (u10 q).coeff e) Set.univ ∧
        AnalyticOnNhd ℂ (fun q => (u01 q).coeff e) Set.univ) ∧
      (∀ q : K5Dir,
        let k : MPt := fun u =>
          if u = (0, 0) then q 0 * q 1 else
          if u = (1, 0) then -q 1 else
          if u = (0, 1) then -q 0 else 1
        wRayD k (u00 q) = (1 / 2 : ℂ) • wTensorValue h.1 k) ∧
      (∀ x : MPt, ∀ ϱ ζ : ℂ, (2 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 2 →
        ζ * MvPolynomial.eval x (u10 ![ϱ, ζ⁻¹]) - MvPolynomial.eval x (u00 ![ϱ, ζ]) =
          ampTaylorCoeff (fun t : ℂ =>
            generationInitialPlus a
              ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
                -(t * (x (0, 1) + ϱ * x (1, 1))), ζ]) (m + 3)) ∧
      (∀ x : MPt, ∀ ϱ ζ : ℂ, (2 : ℝ)⁻¹ < ‖ϱ‖ → ‖ϱ‖ < 2 →
        ϱ * MvPolynomial.eval x (u01 ![ϱ⁻¹, ζ]) - MvPolynomial.eval x (u00 ![ϱ, ζ]) =
          ampTaylorCoeff (fun t : ℂ =>
            generationInitialMinus a
              ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
                -(t * (x (0, 1) + ϱ * x (1, 1))), ζ]) (m + 3)) := by
  obtain ⟨hcPlus, hcDual⟩ := sp_originalInput_expBounded ha
  let cp : ℕ → ℕ → ℂ := fun a' j' => residuePlusArray (generationPlus a) (m + 4) a' j'
  let cm : ℕ → ℕ → ℂ := fun a' j' =>
    derivedDualArray (residueMinusArray (generationMinus a)) (m + 4) j' a'
  let hPos : D5Tensor := ∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1),
    cp a' j' • spPosMetric m a' j'
  let hNeg : D5Tensor := ∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5),
    cm a' j' • spNegMetric m a' j'
  let hTot : D5Tensor := hPos + hNeg
  have hPos_mem : hPos ∈ d5SymTF (m + 2) :=
    Submodule.sum_mem _ fun a' ha' => Submodule.sum_mem _ fun j' _ =>
      Submodule.smul_mem _ _ (spPosMetric_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')) j')
  have hNeg_mem : hNeg ∈ d5SymTF (m + 2) :=
    Submodule.sum_mem _ fun a' _ => Submodule.sum_mem _ fun j' hj' =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (spSwapTensor_mem (spPosMetric_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) a')))
  have hTot_mem : hTot ∈ d5SymTF (m + 2) := Submodule.add_mem _ hPos_mem hNeg_mem
  let h : d5SymTF (m + 2) := ⟨hTot, hTot_mem⟩
  let u00 : K5Dir → D5Poly := fun q =>
    (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1), cp a' j' • spPosU00 m a' j' q) +
    (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5), cm a' j' • spNegU00 m a' j' q)
  let u10 : K5Dir → D5Poly := fun q =>
    (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1), cp a' j' • spPosU10 m a' j' q) +
    (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5), cm a' j' • spNegU10 m a' j' q)
  let u01 : K5Dir → D5Poly := fun q =>
    (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1), cp a' j' • spPosU01 m a' j' q) +
    (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5), cm a' j' • spNegU01 m a' j' q)
  have hsym := C_5_symbol_correction (m + 2) (by omega)
  -- 1. `d5Obstruction (m + 2) (mk h) = 0` because `d5LinRicci hTot = 0`
  have hRic0 : d5LinRicci hTot = 0 := by
    have hPos_ric : d5LinRicci hPos = 0 := by
      dsimp only [hPos]
      rw [sp_d5LinRicci_sum]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [sp_d5LinRicci_sum]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [sp_d5LinRicci_smul, spPosMetric, spWaveTensor_linRicci (spZetaCoeff_wave _ _ _), smul_zero]
    have hNeg_ric : d5LinRicci hNeg = 0 := by
      dsimp only [hNeg]
      rw [sp_d5LinRicci_sum]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [sp_d5LinRicci_sum]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [sp_d5LinRicci_smul, spNegMetric, sp_d5LinRicci_smul]
      have hsw0 : d5LinRicci (spSwapTensor (spPosMetric m j' a')) = 0 := by
        funext b c
        rw [spSwapTensor_linRicci, spPosMetric, spWaveTensor_linRicci (spZetaCoeff_wave _ _ _)]
        exact map_zero _
      rw [hsw0, smul_zero, smul_zero]
    dsimp only [hTot]; rw [sp_d5LinRicci_add, hPos_ric, hNeg_ric, add_zero]
  have hObs0 : d5Obstruction (m + 2) (Submodule.Quotient.mk h) = 0 := by
    obtain ⟨hP, hEq⟩ := hsym.1 h
    rw [hEq]
    have hSTF : d5SchoutenTF h.1 = 0 := by
      have hS : d5Schouten h.1 = 0 := by unfold d5Schouten; simp [h, hRic0]
      change d5TF (d5Schouten h.1) = 0
      rw [hS, map_zero]
    have hzero : (⟨d5SchoutenTF h.1, hP⟩ : d5SymTF (m + 2 - 2)) = 0 := Subtype.ext hSTF
    rw [hzero, Submodule.Quotient.mk_zero]
  -- 2. `d5Record (m + 2) (mk h) = (generationPlus a m, generationMinus a m)`
  have hRec_eq : d5Record (m + 2) (Submodule.Quotient.mk h) =
      (generationPlus a m, generationMinus a m) := by
    let pEl (a' : Fin (m + 5)) (j' : Fin (m + 1)) : d5SymTF (m + 2) :=
      ⟨spPosMetric m a'.1 j'.1, spPosMetric_mem (by omega) j'.1⟩
    let sEl (a' : Fin (m + 1)) (j' : Fin (m + 5)) : d5SymTF (m + 2) :=
      ⟨spSwapTensor (spPosMetric m j'.1 a'.1), spSwapTensor_mem (spPosMetric_mem (by omega) a'.1)⟩
    have hh_eq : h =
        (∑ a' : Fin (m + 5), ∑ j' : Fin (m + 1), cp a'.1 j'.1 • pEl a' j') +
        (∑ a' : Fin (m + 1), ∑ j' : Fin (m + 5), (cm a'.1 j'.1 * (-1 : ℂ) ^ m) • sEl a' j') := by
      apply Subtype.ext
      change hTot = _
      simp only [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        pEl, sEl, hTot, hPos, hNeg, spNegMetric, smul_smul]
      congr 1
      · rw [Fin.sum_univ_eq_sum_range (f := fun a' =>
          ∑ j' : Fin (m + 1), cp a' j'.1 • spPosMetric m a' j'.1)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun j' => cp a' j' • spPosMetric m a' j') (m + 1)).symm
      · rw [Fin.sum_univ_eq_sum_range (f := fun a' =>
          ∑ j' : Fin (m + 5), (cm a' j'.1 * (-1 : ℂ) ^ m) • spSwapTensor (spPosMetric m j'.1 a'))]
        refine Finset.sum_congr rfl fun a' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun j' =>
          (cm a' j' * (-1 : ℂ) ^ m) • spSwapTensor (spPosMetric m j' a')) (m + 5)).symm
    have hmk_sum : (Submodule.Quotient.mk h : D5C (m + 2)) =
        (∑ a' : Fin (m + 5), ∑ j' : Fin (m + 1),
          cp a'.1 j'.1 • (Submodule.Quotient.mk (pEl a' j') : D5C (m + 2))) +
        (∑ a' : Fin (m + 1), ∑ j' : Fin (m + 5),
          (cm a'.1 j'.1 * (-1 : ℂ) ^ m) • (Submodule.Quotient.mk (sEl a' j') : D5C (m + 2))) := by
      change Submodule.mkQ _ h = _
      rw [hh_eq, map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a' _ => ?_
        rw [map_sum]; exact Finset.sum_congr rfl fun j' _ => map_smul _ _ _
      · refine Finset.sum_congr rfl fun a' _ => ?_
        rw [map_sum]; exact Finset.sum_congr rfl fun j' _ => map_smul _ _ _
    have hrec_expand : d5Record (m + 2) (Submodule.Quotient.mk h) =
        (∑ a' : Fin (m + 5), ∑ j' : Fin (m + 1), cp a'.1 j'.1 • d5RecordFun m (spPosMetric m a'.1 j'.1)) +
        (∑ a' : Fin (m + 1), ∑ j' : Fin (m + 5),
          (cm a'.1 j'.1 * (-1 : ℂ) ^ m) • d5RecordFun m (spSwapTensor (spPosMetric m j'.1 a'.1))) := by
      rw [hmk_sum, map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a' _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [map_smul, hsym.2.2.1 (pEl a' j')]
        rfl
      · refine Finset.sum_congr rfl fun a' _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [map_smul, hsym.2.2.1 (sEl a' j')]
        rfl
    have hRic_pos : ∀ a' j', d5LinRicci (spPosMetric m a' j') = 0 := fun a' j' =>
      spWaveTensor_linRicci (spZetaCoeff_wave _ _ _)
    rw [hrec_expand]
    apply Prod.ext
    · apply Spinor.mixedComponent_ext
      intro a₁ j₁
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, map_add, map_sum, map_smul, smul_eq_mul]
      have hneg_zero : (∑ a' : Fin (m + 1), ∑ j' : Fin (m + 5),
            (cm a'.1 j'.1 * (-1 : ℂ) ^ m) *
              Spinor.mixedComponent ℂ (m + 4) m a₁ j₁
                (d5RecordFun m (spSwapTensor (spPosMetric m j'.1 a'.1))).1) = 0 :=
        Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun j' _ => by
          rw [← sp_residuePlusComp_fin, (spSwapTensor_record (hRic_pos j'.1 a'.1)).1,
            (spPosMetric_record (by omega : j'.1 ≤ m + 4) (by omega : a'.1 ≤ m)).2, mul_zero]
      rw [hneg_zero, add_zero]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single j₁]
        · rw [← sp_residuePlusComp_fin, (spPosMetric_record (by omega : a₁.1 ≤ m + 4) (by omega : j₁.1 ≤ m)).1]
          simp only [and_self, ↓reduceIte, cp]
          rw [sp_residuePlusArray_add4]
          have hfac : (((m + 4 - a₁.1).factorial * a₁.1.factorial : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          rw [div_mul_cancel₀ _ hfac, sp_residuePlusComp_fin]
        · intro j' _ hj'
          rw [← sp_residuePlusComp_fin, (spPosMetric_record (by omega : a₁.1 ≤ m + 4) (by omega : j'.1 ≤ m)).1]
          have hne : j₁.1 ≠ j'.1 := fun h => hj' (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [← sp_residuePlusComp_fin, (spPosMetric_record (by omega : a'.1 ≤ m + 4) (by omega : j'.1 ≤ m)).1]
        have hne : a₁.1 ≠ a'.1 := fun h => ha' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · apply Spinor.mixedComponent_ext
      intro a₁ j₁
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, map_add, map_sum, map_smul, smul_eq_mul]
      have hpos_zero : (∑ a' : Fin (m + 5), ∑ j' : Fin (m + 1),
            cp a'.1 j'.1 * Spinor.mixedComponent ℂ m (m + 4) a₁ j₁ (d5RecordFun m (spPosMetric m a'.1 j'.1)).2) = 0 :=
        Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun j' _ => by
          rw [← sp_residueMinusComp_fin, (spPosMetric_record (by omega : a'.1 ≤ m + 4) (by omega : j'.1 ≤ m)).2, mul_zero]
      rw [hpos_zero, zero_add]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single j₁]
        · rw [← sp_residueMinusComp_fin, (spSwapTensor_record (hRic_pos j₁.1 a₁.1)).2,
            (spPosMetric_record (by omega : j₁.1 ≤ m + 4) (by omega : a₁.1 ≤ m)).1]
          simp only [and_self, ↓reduceIte, cm]
          rw [sp_derivedDualArray_add4, derivedDualMultiplier, sp_residueMinusComp_fin]
          have hf1 : (((m - a₁.1).factorial * a₁.1.factorial : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          have hf2 : (((m + 4 - j₁.1).factorial * j₁.1.factorial : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
            rw [← mul_pow]; norm_num
          have hcalc : ∀ x f1 f2 : ℂ, f1 ≠ 0 → f2 ≠ 0 →
              ((-1 : ℂ) ^ m * f1 / f2 * (x / f1) * (-1 : ℂ) ^ m) * f2 = x := by
            intro x f1 f2 h1 h2
            have h1' : ((-1 : ℂ) ^ m * f1 / f2 * (x / f1) * (-1 : ℂ) ^ m) * f2 =
                ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((f1 / f1) * (f2 / f2) * x) := by ring
            rw [h1', hsign, div_self h1, div_self h2]; ring
          exact hcalc _ _ _ hf1 hf2
        · intro j' _ hj'
          rw [← sp_residueMinusComp_fin, (spSwapTensor_record (hRic_pos j'.1 a₁.1)).2,
            (spPosMetric_record (by omega : j'.1 ≤ m + 4) (by omega : a₁.1 ≤ m)).1]
          have hne : j₁.1 ≠ j'.1 := fun h => hj' (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [← sp_residueMinusComp_fin, (spSwapTensor_record (hRic_pos j'.1 a'.1)).2,
          (spPosMetric_record (by omega : j'.1 ≤ m + 4) (by omega : a'.1 ≤ m)).1]
        have hne : a₁.1 ≠ a'.1 := fun h => ha' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₁) h
  -- 3. Combine via `C_5_symbol_correction`: `d5L (m + 2) (d5Obstruction (m + 2) x) = x - d5Iota (m + 2) (d5Record (m + 2) x)`
  have hIota_eq : (Submodule.Quotient.mk h : D5C (m + 2)) =
      d5Iota (m + 2) (generationPlus a m, generationMinus a m) := by
    have hrel := hsym.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Submodule.Quotient.mk h)
    have hL0 : d5L (m + 2) 0 = 0 :=
      (hsym.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (Submodule.zero_mem _) 0 (map_zero _) (map_zero _)).symm
    rw [hObs0, hL0, hRec_eq] at hrel
    exact (sub_eq_zero.mp hrel.symm)
  refine ⟨h, u00, u10, u01, hIota_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    refine ⟨Submodule.add_mem _ (Submodule.sum_mem _ fun a' ha' => Submodule.sum_mem _ fun j' _ =>
        Submodule.smul_mem _ _ (spPosU_hom (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')) j' q).1)
        (Submodule.sum_mem _ fun a' _ => Submodule.sum_mem _ fun j' hj' =>
        Submodule.smul_mem _ _ (spNegU_hom (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) q).1),
      Submodule.add_mem _ (Submodule.sum_mem _ fun a' ha' => Submodule.sum_mem _ fun j' _ =>
        Submodule.smul_mem _ _ (spPosU_hom (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')) j' q).2.1)
        (Submodule.sum_mem _ fun a' _ => Submodule.sum_mem _ fun j' hj' =>
        Submodule.smul_mem _ _ (spNegU_hom (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) q).2.1),
      Submodule.add_mem _ (Submodule.sum_mem _ fun a' ha' => Submodule.sum_mem _ fun j' _ =>
        Submodule.smul_mem _ _ (spPosU_hom (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')) j' q).2.2)
        (Submodule.sum_mem _ fun a' _ => Submodule.sum_mem _ fun j' hj' =>
        Submodule.smul_mem _ _ (spNegU_hom (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) q).2.2)⟩
  · intro e
    have hcadd : ∀ p q : D5Poly, (p + q).coeff e = p.coeff e + q.coeff e :=
      fun p q => (MvPolynomial.lcoeff ℂ e).map_add p q
    refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_⟩
    · have heq : (fun w => (u00 w).coeff e) = fun w =>
          (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1), cp a' j' * (spPosU00 m a' j' w).coeff e) +
          (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5), cm a' j' * (spNegU00 m a' j' w).coeff e) := by
        funext w; dsimp only [u00]; rw [hcadd]; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [heq]
      exact (Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun j' _ =>
        analyticAt_const.fun_mul ((spPosU_analytic m a' j' e).1 q (Set.mem_univ _))).fun_add
        (Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun j' _ =>
          analyticAt_const.fun_mul ((spNegU_analytic m a' j' e).1 q (Set.mem_univ _)))
    · have heq : (fun w => (u10 w).coeff e) = fun w =>
          (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1), cp a' j' * (spPosU10 m a' j' w).coeff e) +
          (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5), cm a' j' * (spNegU10 m a' j' w).coeff e) := by
        funext w; dsimp only [u10]; rw [hcadd]; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [heq]
      exact (Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun j' _ =>
        analyticAt_const.fun_mul ((spPosU_analytic m a' j' e).2.1 q (Set.mem_univ _))).fun_add
        (Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun j' _ =>
          analyticAt_const.fun_mul ((spNegU_analytic m a' j' e).2.1 q (Set.mem_univ _)))
    · have heq : (fun w => (u01 w).coeff e) = fun w =>
          (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1), cp a' j' * (spPosU01 m a' j' w).coeff e) +
          (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5), cm a' j' * (spNegU01 m a' j' w).coeff e) := by
        funext w; dsimp only [u01]; rw [hcadd]; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [heq]
      exact (Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun j' _ =>
        analyticAt_const.fun_mul ((spPosU_analytic m a' j' e).2.2 q (Set.mem_univ _))).fun_add
        (Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun j' _ =>
          analyticAt_const.fun_mul ((spNegU_analytic m a' j' e).2.2 q (Set.mem_univ _)))
  · intro q k
    have hk_eq : k = spFlatRayDir q := funext fun ⟨u1, u2⟩ => by
      fin_cases u1 <;> fin_cases u2 <;> simp [k, spFlatRayDir]
    rw [hk_eq]
    have hw_add : ∀ H₁ H₂ : D5Tensor, wTensorValue (H₁ + H₂) (spFlatRayDir q) =
        wTensorValue H₁ (spFlatRayDir q) + wTensorValue H₂ (spFlatRayDir q) := fun H₁ H₂ => by
      unfold wTensorValue; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    have hw_smul : ∀ (c : ℂ) (H : D5Tensor), wTensorValue (c • H) (spFlatRayDir q) =
        c • wTensorValue H (spFlatRayDir q) := fun c H => by
      unfold wTensorValue; simp only [Pi.smul_apply, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_; congr 1; ring
    have hw_sum : ∀ (s : Finset ℕ) (F : ℕ → D5Tensor),
        wTensorValue (∑ i ∈ s, F i) (spFlatRayDir q) = ∑ i ∈ s, wTensorValue (F i) (spFlatRayDir q) := by
      intro s F
      induction s using Finset.induction with
      | empty => unfold wTensorValue; simp
      | insert i s hi ih => rw [Finset.sum_insert hi, hw_add, ih, Finset.sum_insert hi]
    dsimp only [u00, h, hTot, hPos, hNeg]
    rw [map_add, hw_add, smul_add]
    congr 1
    · rw [map_sum, hw_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a' ha' => ?_
      rw [map_sum, hw_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      rw [sp_wRayD_smul, hw_smul, spPosU00_rayD (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) q, smul_comm]
    · rw [map_sum, hw_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a' ha' => ?_
      rw [map_sum, hw_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      rw [sp_wRayD_smul, hw_smul, spNegU00_rayD (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) q, smul_comm]
  · intro x ϱ ζ hζ1 hζ2
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹).trans hζ1)
    have htay := sp_cechNormalSeries_posLift_taylor hcPlus m x (ϱ := ϱ) hζ1 hζ2
    change _ = ampTaylorCoeff (fun t : ℂ => p9PosLift
      (fun u : P9Base => cechNormalSeries 2 (residuePlusArray (generationPlus a)) (![u 0, u 1], u 2)) _) (m + 3)
    rw [htay]
    let w1 : P9Pt := ![x (0, 0) + ζ * x (0, 1), x (1, 0) + ζ * x (1, 1), ϱ,
      -(x (0, 1) + ϱ * x (1, 1)), ζ]
    have hw1 : (![(1 : ℂ) * (x (0, 0) + ζ * x (0, 1)), (1 : ℂ) * (x (1, 0) + ζ * x (1, 1)), ϱ,
        -((1 : ℂ) * (x (0, 1) + ϱ * x (1, 1))), ζ] : P9Pt) = w1 := by
      funext idx; fin_cases idx <;> simp [w1]
    dsimp only
    rw [hw1]
    obtain ⟨h0, h1, _⟩ := sp_cechNormalTerm_baseD_eq (residuePlusArray (generationPlus a)) (m + 4)
      (y := p9PosChart w1) (by simpa [p9PosChart, w1] using hζ0)
    have hlift_sum : p9PosLift (fun u : P9Base =>
          cechNormalTerm 2 (residuePlusArray (generationPlus a)) (m + 4) (![u 0, u 1], u 2)) w1 =
        ∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1),
          cp a' j' * p9PosLift (fun u : P9Base => cechNormalMonomial (m + 4) a' j' (![u 0, u 1], u 2)) w1 := by
      unfold p9PosLift
      rw [h1, h0, show cechJCount 2 (m + 4) = m + 1 by unfold cechJCount; omega,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j' _ => by dsimp only [cp]; ring
    rw [hlift_sum]
    dsimp only [u10, u00]
    simp only [map_add, map_sum, MvPolynomial.smul_eval, mul_add]
    have hneg0 : ζ * (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5),
          cm a' j' * MvPolynomial.eval x (spNegU10 m a' j' ![ϱ, ζ⁻¹])) -
        (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5),
          cm a' j' * MvPolynomial.eval x (spNegU00 m a' j' ![ϱ, ζ])) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j' _ => ?_
      linear_combination cm a' j' * spNegU_glue_pi m a' j' x ϱ ζ hζ0
    have hpos_eq : ζ * (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1),
          cp a' j' * MvPolynomial.eval x (spPosU10 m a' j' ![ϱ, ζ⁻¹])) -
        (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1),
          cp a' j' * MvPolynomial.eval x (spPosU00 m a' j' ![ϱ, ζ])) =
        ∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1),
          cp a' j' * p9PosLift (fun u : P9Base => cechNormalMonomial (m + 4) a' j' (![u 0, u 1], u 2)) w1 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a' ha' => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      linear_combination cp a' j' * spPosU_glue_pi (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) x ϱ ζ hζ0
    linear_combination hpos_eq + hneg0
  · intro x ϱ ζ hϱ1 hϱ2
    have hϱ0 : ϱ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹).trans hϱ1)
    have htay := sp_cechNormalSeries_negLift_taylor hcDual m x (ζ := ζ) hϱ1 hϱ2
    change _ = ampTaylorCoeff (fun t : ℂ => p9NegLift
      (fun u : P9Base => cechNormalSeries 2 (derivedDualArray (residueMinusArray (generationMinus a)))
        (![u 0, u 1], u 2)) _) (m + 3)
    rw [htay]
    let w1 : P9Pt := ![x (0, 0) + ζ * x (0, 1), x (1, 0) + ζ * x (1, 1), ϱ,
      -(x (0, 1) + ϱ * x (1, 1)), ζ]
    have hw1 : (![(1 : ℂ) * (x (0, 0) + ζ * x (0, 1)), (1 : ℂ) * (x (1, 0) + ζ * x (1, 1)), ϱ,
        -((1 : ℂ) * (x (0, 1) + ϱ * x (1, 1))), ζ] : P9Pt) = w1 := by
      funext idx; fin_cases idx <;> simp [w1]
    dsimp only
    rw [hw1]
    obtain ⟨h0, h1, _⟩ := sp_cechNormalTerm_baseD_eq
      (derivedDualArray (residueMinusArray (generationMinus a))) (m + 4)
      (y := p9NegChart w1) (by simpa [p9NegChart, w1] using hϱ0)
    have hlift_sum : p9NegLift (fun u : P9Base =>
          cechNormalTerm 2 (derivedDualArray (residueMinusArray (generationMinus a))) (m + 4)
            (![u 0, u 1], u 2)) w1 =
        ∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5),
          cm a' j' * p9NegLift (fun u : P9Base => cechNormalMonomial (m + 4) j' a' (![u 0, u 1], u 2)) w1 := by
      unfold p9NegLift
      rw [h1, h0, show cechJCount 2 (m + 4) = m + 1 by unfold cechJCount; omega,
        ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => by dsimp only [cm]; ring
    rw [hlift_sum]
    dsimp only [u01, u00]
    simp only [map_add, map_sum, MvPolynomial.smul_eval, mul_add]
    have hpos0 : ϱ * (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1),
          cp a' j' * MvPolynomial.eval x (spPosU01 m a' j' ![ϱ⁻¹, ζ])) -
        (∑ a' ∈ Finset.range (m + 5), ∑ j' ∈ Finset.range (m + 1),
          cp a' j' * MvPolynomial.eval x (spPosU00 m a' j' ![ϱ, ζ])) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j' _ => ?_
      linear_combination cp a' j' * spPosU_glue_kap m a' j' x ϱ ζ hϱ0
    have hneg_eq : ϱ * (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5),
          cm a' j' * MvPolynomial.eval x (spNegU01 m a' j' ![ϱ⁻¹, ζ])) -
        (∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5),
          cm a' j' * MvPolynomial.eval x (spNegU00 m a' j' ![ϱ, ζ])) =
        ∑ a' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 5),
          cm a' j' * p9NegLift (fun u : P9Base => cechNormalMonomial (m + 4) j' a' (![u 0, u 1], u 2)) w1 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a' ha' => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      linear_combination cm a' j' * spNegU_glue_kap (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) x ϱ ζ hϱ0
    linear_combination hpos0 + hneg_eq


@[expose] public section

theorem S_5_ft13_seed_primitives_v1_v1
    (h1 : T_3_1_residue_contour_rep_independent)
    (h2 : T_3_1_residue_correspondence)
    (h3 : T_3_1_residue_encoder_supported)
    (h4 : T_3_1_residue_factorial_iff_exp)
    (h5 : T_5_derived_dual_exp_transfer)
    (h6 : T_5_jet_coeff_basic)
    (h7 : T_5_poly_pderiv_hom)
    (h8 : T_5_symbol_correction)
    (h9 : T_6_jet_coeff_trunc_formula)
    (h10 : T_6_jet_trunc_ring_hom)
    (h11 : T_holo_series_differentiable)
    (h12 : T_holo_series_fderiv) :
    T_5_ft13_seed_primitives_v1 := by
  have : FT13SeedPrimCtx := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  intro a
  exact ft13_seed_primitives_of_originalInput (a := a)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
